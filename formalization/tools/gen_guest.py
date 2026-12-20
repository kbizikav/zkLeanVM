#!/usr/bin/env python3
"""Writes the proofs of a compiled program's families of functions: the functions the compiler
specializes by a constant, one by value, whose proofs differ as their instructions do.

  python3 tools/gen_guest.py PROGRAM.json Guest.Node Guest/Node [--param] [FAMILY ...]

PROGRAM.json is the one `gen_program.py` reads. With `--param`, the program is one of
`gen_program.py --holes`, `program k` for `k : Caps`, and each proof holds for any `k`. Each family is a file `DIR/Gen<Family>.lean`
(not in the repository): a theorem by member, read off its instructions by `Guest.Sem`. A member
whose instructions are not of the shape its family's proof is written for stops the generation.
"""
import json
import os
import random
import re
import sys
from functools import partial

PROBE = "  trace_state\n" if os.environ.get("PROBE") else ""  # to see what a lemma is given
RETURN = {"op": "jump", "cond": {"c": 1}, "dest": {"m": 0}, "fp": {"m": 1}}
# `assert False`: `0 * fp = 1`
PANIC = {"op": "mul", "a": {"c": 0}, "c": {"fp": 0}, "res": {"c": 1}}


def header(namespace, family, doc, uses=(), more=()):
    """A family's file, to its first theorem; `uses` are the families its proofs call, `more`
    the modules that state what it proves."""
    imports = "".join(f"public import {namespace}.Gen{u}\n" for u in uses)
    imports += "".join(f"public import {module}\n" for module in more)
    return f"""module

public import {namespace}.Code
{imports}public import Guest.Chain
public import LeanVM.Guest.Bits

@[expose] public section

/-!
# {doc}

Written by `tools/gen_guest.py` (`./check-all.sh guest`).
-/

namespace {namespace}.{family}

open LeanVMStatement LeanVM LeanVM.Guest

variable (permute : List F → List F) (m : Memory)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem size_le : program.code.size ≤ P := by
  rw [size_eq]
  decide

"""


def members(labels, prefix):
    """The members of a family, by their constant: (value, pc)."""
    assert all(n[len(prefix):].isdigit() for n, _ in labels if n.startswith(prefix))
    return sorted((int(n[len(prefix):]), pc) for n, pc in labels if n.startswith(prefix))


def goto(code, pc):
    """Where a jump that is always taken, within the frame, goes."""
    c = code[pc]
    if c["op"] == "jump" and c["cond"] == {"c": 1} and "c" in c["dest"] and c["fp"] == {"fp": 0}:
        return c["dest"]["c"]


def meet(code, a, b):
    """Where the runs from two addresses first meet, if they do before either returns: a run
    goes on where a call returns, by a test's jump, and where a branch's sides meet."""
    def passed(pc):
        out = []
        while pc not in out:
            out.append(pc)
            c = code[pc]
            if goto(code, pc) is not None:
                pc = goto(code, pc)
            elif c["op"] == "jump" and c["cond"] == {"c": 1} and "c" in c["dest"]:
                ret = next((code[q]["res"] for q in reversed(out) if code[q]["op"] == "deref"
                            and (code[q]["s0"], code[q]["s1"]) == (c["fp"]["m"], 0)), None)
                if ret is None or "c" not in ret:
                    break
                pc = ret["c"]
            elif c["op"] == "jump" and "c" in c["dest"] and c["fp"] == {"fp": 0}:
                other = pc + 1
                while goto(code, other) is not None:
                    other = goto(code, other)
                pc = c["dest"]["c"] if code[other] == PANIC else meet(code, pc + 1, c["dest"]["c"])
                if pc is None:
                    break
            elif c["op"] == "jump":
                break
            else:
                pc += 1
        return out
    other = set(passed(b))
    return next((pc for pc in passed(a) if pc in other), None)


def met(path):
    """A run up to where it meets another, with its branches: each end that is there, marked."""
    if path and path[-1][0] == "branch":
        return path[:-1] + [("branch", {k: met(v) for k, v in path[-1][1].items()})]
    return path if path and path[-1][0] in ("panic", "ret", "tail") else path + [("met", None)]


def run(code, pc, until=None, ends=None, tables=(), joins=False, panics=False):
    """The run of a function whose branches are tests that fail on one side, up to its return:
    the instructions executed, each a `fact` (it leaves one), a `goto`, a `test` (it passes by
    its jump, the other side being an `assert False` after so many jumps) or the `ret`: the
    jump to an address read from the memory, which ends it. Or up to `until`. A `branch` whose
    sides both go on ends it too, with the run from each, and so does a `tail`: the call of a
    function that is to return where this one would. `ends` is given where it returns.
    `tables` are, in order, the tables of calls the run goes through by an index that is not
    the code's (`entries`: each with its `name`, `callees`, `spec`, and `hyps` or `special`
    if any, or what gives these of the code, where the table is, its stride and the cell of
    its index): the run goes
    on where their entries all go. With `joins`, a branch whose sides meet before either
    returns is a `join`: the run from each side to there with its branches (`met`), and the
    run goes on. With
    `panics`, an `assert False` that is not a test's other side ends the run: a `panic`."""
    out = []
    while True:
        if pc == until:
            return out
        c = code[pc]
        if c["op"] == "jump" and "m" in c["dest"]:
            # into a table, where the code fixes the index: `switch`, by the two facts
            add = next((t for t in range(len(out) - 1, -1, -1) if out[t][0] == "fact"
                        and out[t][1]["op"] == "add" and out[t][1]["res"] == c["dest"]
                        and "c" in out[t][1]["a"]), None)
            idx = next((t for t in range(len(out) - 1, -1, -1) if out[t][0] == "fact"
                        and out[t][1]["op"] == "add" and out[t][1]["a"] == {"c": 0}
                        and out[t][1]["c"] == out[add][1]["c"] and "c" in out[t][1]["res"]),
                       None) if add is not None else None
            if c["fp"] == {"fp": 0} and idx is not None:
                pc = out[add][1]["a"]["c"] + out[idx][1]["res"]["c"]
                out.append(("switch", {"to": pc, "add": add, "idx": idx}))
                continue
            if c["fp"] == {"fp": 0} and tables:
                t, tables = tables[0], tables[1:]
                mul = next(i for i in range(len(out) - 1, -1, -1) if out[i][0] == "fact"
                           and out[i][1]["op"] == "mul" and out[i][1]["res"] == out[add][1]["c"])
                base, stride = out[add][1]["a"]["c"], out[mul][1]["a"]["c"]
                t = dict(t(code, base, stride, out[mul][1]["c"]["m"]) if callable(t) else t)
                hyps, late = t.get("hyps", lambda k: []), t.get("late", lambda k: [])
                t["text"], pc, t["cells"] = entries(
                    code, t["name"], base, stride, t["callees"], t["spec"],
                    lambda k: "".join(f"({n} : {ty}) " for n, ty in hyps(k)), t.get("special"),
                    lambda k: "".join(f" ({n} : {ty})" for n, ty in late(k)))
                t.update(add=add, mul=mul, arg=out[mul][1]["c"]["m"], join=pc, hyps=hyps,
                         late=late,
                         ks=sorted(set(t["callees"]) | set(t.get("special") or {})))
                out.append(("table", t))
                continue
            if ends is not None:
                ends.append(pc)
            return out + [("ret", c)]  # the return, or a call from a table
        if goto(code, pc) is not None:
            out.append(("goto", c))
            pc = goto(code, pc)
        elif c["op"] == "jump" and c["cond"] == {"c": 1} and "c" in c["dest"]:
            # a call: on at its return address, the last written at the new frame
            frame = c["fp"]["m"]
            ret = next(k["res"] for kind, k in reversed(out) if kind == "fact"
                       and k["op"] == "deref" and (k["s0"], k["s1"]) == (frame, 0))
            if ret == {"m": 0}:  # to return where this one would: a loop's next turn
                return out + [("tail", {"to": c["dest"]["c"], "frame": frame})]
            ret = ret["c"]
            out.append(("call", {"to": c["dest"]["c"], "frame": frame, "ret": ret}))
            pc = ret
        elif c["op"] == "jump":
            other, jumps = pc + 1, 0
            while goto(code, other) is not None:
                other, jumps = goto(code, other), jumps + 1
            assert "c" in c["dest"] and c["fp"] == {"fp": 0}, (pc, c)
            if code[other] != PANIC:  # both sides go on: the run from each
                at = meet(code, pc + 1, c["dest"]["c"]) if joins else None
                if at is not None:
                    out.append(("join", {
                        "zero": met(run(code, pc + 1, at, panics=panics)), "at": at,
                        "one": met(run(code, c["dest"]["c"], at, panics=panics))}))
                    pc = at
                    continue
                return out + [("branch", {
                    "zero": run(code, pc + 1, until, ends, tables, joins, panics),
                    "one": run(code, c["dest"]["c"], until, ends, tables, joins, panics)})]
            out.append(("test", jumps))
            pc = c["dest"]["c"]
        elif c == PANIC and panics:  # an `assert False`: no run passes it
            return out + [("fact", c), ("panic", None)]
        else:
            out.append(("fact", c))
            pc += 1


def read(path, callees=None, said=None, pieces=None, chunk=12, hyp="h", tag="c", items=None,
         mem=False, index=None, join=None, joined=0):
    """The Lean that reads a run from `h : After ..`, some steps at a time, down to
    `s : After ..` at the return, and the names it gives the facts, in order. A call is read
    by its function's theorem (`callees`: by address, the term and whether it gives a count of
    steps to take apart; `⟪k⟫` in the term is the fact that says what the new frame has at
    `k`, for what the theorem asks of its frame; or what gives these of what the new frame is
    given that is the code's; a third, the name of a lemma written by hand
    that shows what the theorem asks, of what is known so far: `⟪pre⟫` in the term), and what
    that says is named in `said`: (the call's place in the run,
    the name). `pieces` are the same Lean by where in the run each part ends, for a proof that
    goes on between two. The run is read from `hyp`, the names starting with `tag`; a `branch`
    or a `tail` at its end is read, and left in `s`. `items` are given what is known as the
    run goes, in order: the facts (instruction, name) but those that say where a call returns,
    where a table is, what the calls say, and of a table its index, that it is one the table
    has (by `index`, of the table and what is known so far) and what its entries say. With
    `mem`, that an address read through is in the memory is kept too, after its fact. Where
    two sides meet (`join`), what `join` says of no side is shown there, by what it gives of
    each way there (`z` or `o` by branch), what is known before them and what on it; it is
    all that is kept of the sides. `join` is also given which of the run's joins it is."""
    out, names, where, i, j = "", [], {}, 0, 0
    if path and path[-1][0] == "met":  # (no instruction: the run is there)
        path = path[:-1]
    pieces = [] if pieces is None else pieces
    items = [] if items is None else items
    split = "sem_split_mem" if mem else "sem_split"

    def name(lo, hi, prefix, mem=mem):
        facts = [t for t in range(lo, hi) if path[t][0] == "fact"]
        for k, t in enumerate(facts):
            where[t] = f"{prefix}{k}"
            names.append(where[t])
            items.append((path[t][1], where[t]))
            if mem and path[t][1]["op"] == "deref":
                items.append((None, where[t] + "m"))
        return facts

    while i < len(path):
        end = min(i + chunk, len(path))
        stop = next((t for t in range(i, end)
                     if path[t][0] in ("test", "call", "switch", "branch", "tail", "table",
                                       "join", "panic")),
                    None)
        if stop is not None and path[stop][0] == "test":
            # the test, and the steps to the other side's `assert`
            end = stop + path[stop][1] + 2
            assert all(kind in ("fact", "goto") for kind, _ in path[stop + 1:end]), stop
        elif stop is not None:
            end = stop + 1
        done = len(out)
        # (`s` is replaced, not shadowed: what is left behind is gone through again and again)
        have = "have" if hyp == "h" else "replace"
        out += f"  {have} s := sem_of_after' permute program m size_le {hyp} {end - i}\n"
        out += f"  sem_simp at s\n  {split} s with {tag}{j}x\n"
        # (a test leaves a fact too, after these: its condition is zero or one)
        name(i, end if stop is None else stop, f"{tag}{j}x")
        if stop is not None and path[stop][0] == "test":
            out += "  rcases s with ⟨-, hz, -⟩ | ⟨-, s⟩\n"
            out += "  · exact absurd (hz.trans (zero_mul fp)) one_ne_zero\n"
            if name(stop + 1, end, f"{tag}{j}y", False):
                out += f"  sem_split s with {tag}{j}y\n"
        elif stop is not None and path[stop][0] in ("branch", "tail", "panic"):
            pass
        elif stop is not None and path[stop][0] == "join":
            sides = path[stop][1]
            nth = sum(kind == "join" for kind, _ in path[:stop]) + joined
            out += (f"  obtain ⟨_, {tag}{j}le, s, {tag}{j}j⟩ : ∃ d', d ≤ d' ∧ "
                    f"After permute program m n d' ⟨{sides['at']}, fp⟩\n"
                    f"      ∧ {join('', [], [], nth)} := by\n"
                    f"    rcases s with ⟨{tag}{j}z, s⟩ | ⟨{tag}{j}o, s⟩\n")
            for side in ("zero", "one"):
                t = f"{tag}{j}{side[0]}"

                def there(kind, last, known, way, t=t, side=side):
                    assert kind == "met", kind
                    return PROBE + (f"  exact ⟨_, by omega, s, "
                                    f"{join(side[0] + way[len(t) - 1:], items, known, nth)}⟩\n")
                sub = tree(sides[side], callees, there, None, mem, "s", t, [(None, t)])
                out += "    · " + indent(sub, 4)[6:]
            items.append((None, f"{tag}{j}j"))
        elif stop is not None and path[stop][0] == "table":
            t = path[stop][1]
            k, lo = f"{tag}{j}i", [f"{tag}{j}lo"] if t["ks"][0] else []
            new = [k] + lo + [f"{tag}{j}lt", f"{tag}{j}a", f"{tag}{j}t"]
            # (where the table is, is the program's own: no lemma is given it)
            items[:] = [it for it in items if it[1] != where[t["add"]]]
            out += PROBE + f"  obtain ⟨{', '.join(new[:-1])}⟩ :=\n"
            out += f"    {index(t, items)}\n"
            out += f"  rw [{where[t['add']]}, {where[t['mul']]}, {tag}{j}a] at s\n"
            out += (f"  obtain ⟨_, {tag}{j}le, s, {tag}{j}t⟩ : ∃ d', d ≤ d' ∧ "
                    f"After permute program m n d' ⟨{t['join']}, fp⟩\n"
                    f"      ∧ {t['spec'](k, t['cells'])} := by\n    interval_cases {k}\n")
            for e in t["ks"]:
                hs = "".join(" " + n for n, _ in t["hyps"](e))
                ls = "".join(" " + n for n, _ in t["late"](e))
                out += f"    · exact later ({t['name']}_{e} permute m{hs} s{ls}) (by omega)\n"
            items += [(None, n) for n in new]
        elif stop is not None and path[stop][0] == "switch":
            to = path[stop][1]
            base, v = path[to["add"]][1]["a"]["c"], path[to["idx"]][1]["res"]["c"]
            out += f"  rw [{where[to['add']]}, ← {where[to['idx']]},\n"
            out += f"    show ({v} + {base} : F) = {to['to']} from by decide] at s\n"
            items[:] = [it for it in items if it[1] != where[to["add"]]]
        elif stop is not None:
            # the function's theorem, and back where the new frame says
            call = path[stop][1]
            entry = callees[call["to"]]
            if isinstance(entry, list):  # one for each place the function is called from
                entry = entry[sum(kind == path[stop][0] and c["to"] == call["to"]
                                  for kind, c in path[:stop])]
            if callable(entry):  # or by what the new frame is given that is the code's
                entry = entry({c["s1"]: c["res"]["c"] for kind, c in path[:stop]
                               if kind == "fact" and c["op"] == "deref"
                               and c["s0"] == call["frame"] and "c" in c["res"]})
            term, counted, *pre = entry

            def written(s1):  # the fact that says what the new frame has there
                return next(where[t] for t in range(stop - 1, -1, -1) if path[t][0] == "fact"
                            and path[t][1]["op"] == "deref"
                            and (path[t][1]["s0"], path[t][1]["s1"]) == (call["frame"], s1))
            term = re.sub(r"⟪(\d+)⟫", lambda at: written(int(at.group(1))), term)
            wrote = [written(0), written(1)]
            items[:] = [it for it in items if it[1] not in wrote + [w + "m" for w in wrote]]
            if pre:  # what the function asks of its frame, by a lemma written by hand
                out += PROBE + f"  have {tag}{j}p :=\n    {index(dict(index=pre[0]), items)}\n"
                term = term.replace("⟪pre⟫", f"{tag}{j}p")
                items.append((None, f"{tag}{j}p"))
            items.append((None, f"{tag}{j}k"))
            out += f"  replace s := {term} s\n"
            out += f"  obtain ⟨{f'_, {tag}{j}le, ' if counted else ''}s, {tag}{j}k⟩ := s\n"
            out += f"  rw [{wrote[0]}, {wrote[1]}] at s\n"
            if said is not None:
                said.append((stop, f"{tag}{j}k"))
        pieces.append((end, out[done:]))
        hyp, i, j = "s", end, j + 1
    return out, names


def lines(items, indent, sep=",", width=100):
    """Names, separated and wrapped."""
    out, cur = [], " " * indent
    for i, x in enumerate(items):
        x += sep if i + 1 < len(items) else ""
        if len(cur) + len(x) + 1 > width:
            out.append(cur.rstrip())
            cur = " " * indent
        cur += x + " "
    out.append(cur.rstrip())
    return "\n".join(out).lstrip()


def cells(c):
    """The frame's cells an instruction reads or writes."""
    return [v["m"] for v in c.values() if isinstance(v, dict) and "m" in v]


def closure(facts, of):
    """The equations that give the cells `of` from the function's arguments: the facts of
    the additions that define them, and the cells those are of, in order."""
    by = {c["res"]["m"]: i for i, c in enumerate(facts) if c["op"] == "add" and "m" in c["res"]}
    todo, used = list(of), set()
    while todo:
        k = todo.pop()
        if k in by and by[k] not in used:
            used.add(by[k])
            todo += [x for x in cells(facts[by[k]]) if x != k]
    return sorted(used)


def receive(code: list[dict], labels: list[list], namespace: str) -> str:
    """`fs_receive_chunks(fs, n_chunks)` (fiat_shamir.py): chunks of the transcript absorbed."""
    out = header(namespace, "Receive",
                 "`fs_receive_chunks`: chunks read from the transcript, a function by count",
                 more=["Guest.Receipt"])
    for k, pc in members(labels, "@function_fs_receive_chunks_n_chunks="):
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        script, names = read(path)
        # where the transcript is read from, where it will be, `n_chunks != 0`, the chunks
        assert facts[0] == {"op": "deref", "s0": 2, "s1": 16, "res": {"m": 4}}, (k, pc)
        assert facts[1] == {"op": "add", "a": {"c": 8 * k}, "c": {"m": 4}, "res": {"m": 5}}, (k, pc)
        pos = [i for i, c in enumerate(facts) if c["op"] == "poseidon"]
        new = [i for i, c in enumerate(facts) if c["op"] == "add" and c["res"] == {"m": 3}]
        base = facts[pos[0]]["res"]["fp"]
        assert len(pos) == k and len(new) == 1, (k, pc)
        assert facts[-1] == {"op": "add", "a": {"c": 0}, "c": {"m": 5}, "res": {"m": base + 16 * k}}
        args = f"{{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩)"
        after = f"After permute program m n (d + {len(path)}) ⟨cell m fp, cell m (fp + 1)⟩"
        cells_read = f"permute m {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))"
        out += f"""theorem receipt_{k} {args} :
    {after}
      ∧ Receipt {cells_read} := by
{script}"""
        for i in pos + new + [len(facts) - 1]:
            c = facts[i]
            eqs = closure(facts, [x for x in cells(c) if c["op"] == "poseidon" or {"m": x} != c["res"]])
            if eqs:
                rules = lines([names[e] for e in eqs] + ["guest_code"], 4)
                out += f"  simp only [{rules}] at {names[i]}\n"
        zero = ", add_zero" if k == 1 else ""
        out += f"""  have calls : Guest.Absorbs permute m {k} (cell m (fp + 2)) (cell m (fp + 4))
      (fp + {base}) := by
    simp only [Guest.Absorbs, guest_code]
    exact ⟨{lines([names[i] for i in pos] + ['trivial'], 6)}⟩
  exact ⟨s, received_of permute m (k := {k - 1}) (C := fp + {base}) calls
    (by simpa only [guest_code, Nat.reduceMul{zero}] using {names[new[0]]})
    (by simpa only [guest_code, Nat.reduceMul, Nat.reduceAdd] using {names[-1]}) {names[0]}.symm,
    absorbed_in_bounds calls⟩

theorem receive_{k} {args} :
    {after}
      ∧ Received {cells_read} :=
  (receipt_{k} permute m h).imp_right And.left

"""
    return out + f"end {namespace}.Receive\n"


def sample(code, labels, namespace):
    """`fs_sample_chunks(fs, n_chunks)` (fiat_shamir.py): the rates of that many states."""
    fam = members(labels, "@function_fs_sample_chunks_n_chunks=")
    assert [k for k, _ in fam] == list(range(len(fam)))
    out = header(namespace, "Sample",
                 "`fs_sample_chunks`: rates sampled, a duplex between two, a function by count")
    for k, pc in fam:
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        script, names = read(path)
        one = "(h32 : ef m 32 = 1) " if k >= 2 else ""
        out += f"""theorem sample_{k} {one}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    After permute program m n (d + {len(path)}) ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Sampled permute m {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}"""
        if k == 0:  # the state itself, and no rate
            assert len(facts) == 2 and facts[0]["res"] == {"m": 2} and facts[0]["c"] == {"m": 3}
            out += f"  exact ⟨s, sampled_zero permute m {names[0]}.symm⟩\n\n"
            continue
        if k == 1:  # the state itself, and its rate
            assert [c["res"] for c in facts] == [{"m": 5}, {"m": 2}, {"m": 5}], (k, pc)
            out += f"  exact ⟨s, sampled_one permute m {names[1]}.symm ({names[2]}.symm.trans {names[0]})⟩\n\n"
            continue
        ext = [i for i, c in enumerate(facts) if c["op"] == "ext"]
        pos = [i for i, c in enumerate(facts) if c["op"] == "poseidon"]
        new = [i for i, c in enumerate(facts) if c["op"] == "add" and c["res"] == {"m": 3}]
        assert facts[0]["op"] == "add" and facts[0]["c"] == {"fp": 0} and facts[0]["res"] == {"m": 4}
        samples, base = facts[0]["a"]["c"], facts[pos[0]]["res"]["fp"]
        assert len(pos) == k - 1 and len(ext) == 2 * k and len(new) == 1, (k, pc)
        assert facts[-2]["op"] == "deref" and (facts[-2]["s0"], facts[-2]["s1"]) == (2, 16)
        assert facts[-1] == {"op": "add", "a": {"c": 0}, "c": facts[-2]["res"],
                             "res": {"m": base + 16 * (k - 1)}}, (k, pc)
        for j in range(k):  # a copy of eight cells is two of five
            x, y = ext[2 * j], ext[2 * j + 1]
            eqs = sorted(set(closure(facts, cells(facts[x])) + closure(facts, cells(facts[y]))))
            rules = lines([names[e] for e in eqs] + ["h32", "mul_one", "guest_code"], 4)
            out += f"  simp only [{rules}] at {names[x]} {names[y]}\n"
            out += f"  have cp{j} := cells_eight_of_ef m (by simp only [guest_code])\n"
            out += f"    (by simp only [guest_code]) {names[x]} {names[y]}\n"
        for i in pos + new:
            c = facts[i]
            eqs = closure(facts, [x for x in cells(c) if c["op"] == "poseidon" or {"m": x} != c["res"]])
            if eqs:
                rules = lines([names[e] for e in eqs] + ["guest_code"], 4)
                out += f"  simp only [{rules}] at {names[i]}\n"
        zero = ", add_zero" if k == 2 else ""
        chain = [x for j, i in enumerate(pos) for x in (names[i], f"cp{j + 1}.symm")]
        out += f"""  rw [{names[0]}]
  refine ⟨s, sampled_of permute m (k := {k - 2}) (S := fp + {samples}) (C := fp + {base})
    cp0.symm ?_ (by simpa only [guest_code, Nat.reduceMul{zero}] using {names[new[0]]})
    (by simpa only [guest_code, Nat.reduceMul, Nat.reduceAdd]
      using {names[-1]}.trans {names[-2]}.symm)⟩
  simp only [Samples, guest_code]
  exact ⟨{lines(chain + ['trivial'], 4)}⟩

"""
    out += f"""/-- Where the function for each count is. -/
def pcs : List ℕ := [{lines([str(pc) for _, pc in fam], 2)}]

/-- **`fs_sample_chunks`, by its count**: it returns to its caller, the rates sampled. -/
theorem sample (h32 : ef m 32 = 1) (k : ℕ) (hk : k < {len(fam)}) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨natToF (pcs.getD k 0), fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Sampled permute m k (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
  interval_cases k
"""
    for k, _ in fam:
        out += f"  · exact ⟨_, by omega, sample_{k} permute m {'h32 ' if k >= 2 else ''}h⟩\n"
    return out + f"\nend {namespace}.Sample\n"


def m_(i):
    return {"m": i}


# `assert_trailing_bits_are_zeros`, up to its test `top7 == 127`: the same in every member
TRAILING = [
    {"op": "add", "a": {"c": 1}, "c": m_(5), "res": {"c": 4096}},
    {"op": "deref", "s0": 3, "s1": 0, "res": m_(6)},
    {"op": "add", "a": m_(3), "c": m_(7), "res": m_(5)},
    {"op": "deref", "s0": 7, "s1": 0, "res": m_(8)},
    {"op": "deref", "s0": 4, "s1": 0, "res": m_(9)},
    {"op": "add", "a": m_(4), "c": m_(10), "res": m_(5)},
    {"op": "deref", "s0": 10, "s1": 0, "res": m_(11)},
    {"op": "add", "a": {"c": 0}, "c": m_(3), "res": m_(12)},
    {"op": "mul", "a": {"c": 4096}, "c": m_(4), "res": m_(14)},
    {"op": "add", "a": m_(12), "c": m_(14), "res": m_(13)},
    {"op": "add", "a": m_(15), "c": m_(2), "res": m_(13)},
    {"op": "mul", "a": {"c": 127}, "c": m_(15), "res": m_(16)},
    {"op": "add", "a": {"c": 1}, "c": m_(17), "res": {"c": 128}},
    {"op": "deref", "s0": 16, "s1": 0, "res": m_(18)},
    {"op": "add", "a": m_(16), "c": m_(19), "res": m_(17)},
    {"op": "deref", "s0": 19, "s1": 0, "res": m_(20)},
    {"op": "add", "a": {"c": 127}, "c": m_(21), "res": m_(16)},
    {"op": "mul", "a": m_(21), "c": m_(22), "res": m_(23)},
    {"op": "add", "a": m_(24), "c": m_(23), "res": {"c": 1}},
    {"op": "mul", "a": m_(24), "c": m_(21), "res": {"c": 0}},
]


def trailing(code, labels, namespace):
    """`assert_trailing_bits_are_zeros(value, bits)` (fiat_shamir.py): a value's low bits are
    zero, by a hint of its bits."""
    fam = members(labels, "@function_assert_trailing_bits_are_zeros_bits=")
    assert [b for b, _ in fam] == list(range(len(fam)))
    out = header(namespace, "Trailing",
                 "`assert_trailing_bits_are_zeros`: low bits that are zero, a function by count")
    for b, pc in fam:
        n = len(TRAILING)
        assert code[pc:pc + n] == TRAILING, (b, pc)
        test = code[pc + n]
        assert test["op"] == "jump" and test["cond"] == m_(23) and test["fp"] == {"fp": 0}
        # `top7 != 127`: on; if not, the chunks are zero, and on
        join = goto(code, test["dest"]["c"])
        other = goto(code, pc + n + 1)
        assert code[other] == {"op": "add", "a": {"c": 0}, "c": m_(13), "res": {"c": 0}}
        assert goto(code, other + 1) == join, (b, pc)
        tail = []
        while code[join + len(tail)] != RETURN:
            tail.append(code[join + len(tail)])
        # the tail: chunks that are zero, then what is left of one, divided, is small
        zeros = [i for i, c in enumerate(tail)
                 if c["op"] == "add" and c["a"] == {"c": 0} and c["res"] == {"c": 0}]
        assert [tail[i]["c"] for i in zeros] == [m_(3), m_(4)][:b // 12], (b, pc)
        rest = tail[len(zeros):]
        script = ""
        for i in zeros:
            cell = tail[i]["c"]["m"]
            script += f"  have z{i} : 0 = (cell m (fp + {cell})).val := congrArg Fin.val c{i}\n"
        if rest:
            mul, o = rest[0], len(zeros)
            assert mul["op"] == "mul" and mul["res"] == m_([3, 4, 16][len(zeros)]), (b, pc)
            scale, q = mul["a"]["c"], mul["c"]
            assert scale == 2 ** (b - 12 * len(zeros))
            if rest[1]["op"] == "add":  # the bound, set here
                bound, lim = rest[1]["res"]["c"], rest[1]["c"]
                assert rest[1]["a"] == {"c": 1}
                rest, o, kfact = rest[2:], o + 2, f"c{o + 1}"
            else:  # one set at the start: 4096 or 128
                lim, rest, o = rest[2]["res"], rest[1:], o + 1
                bound, kfact = {5: (4096, "a0"), 17: (128, "a12")}[lim["m"]]
            assert bound * scale == [4096, 4096, 128][len(zeros)], (b, pc)
            assert len(rest) == 3 and rest[0]["op"] == "deref" and rest[2]["op"] == "deref"
            assert (rest[0]["s0"], rest[0]["s1"]) == (q["m"], 0) and rest[2]["s1"] == 0
            assert rest[1] == {"op": "add", "a": q, "c": m_(rest[2]["s0"]), "res": lim}, (b, pc)
            if scale != 1:
                script += f"""  have hx := val_scaled (s := {scale}) (lt_of_in m hm c{o}m c{o + 2}m c{o + 1} {kfact} (by decide))
    c{len(zeros)} (by decide)
"""
        else:
            assert b == 24
        out += f"""theorem trailing_{b} (hm : m.size ≤ 2 ^ 26) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ (cell m (fp + 2)).val % 2 ^ {b} = 0 := by
  have s := sem_of_after' permute program m size_le h {n + 1}
  sem_simp at s
  sem_split_mem s with a
  rw [a7] at a9
  obtain ⟨d', le, s, h127⟩ : ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩
      ∧ (cell m (fp + 16) = 127 → cell m (fp + 13) = 0) := by
    rcases s with ⟨hc, s⟩ | ⟨hc, s⟩
    · have s := sem_of_after' permute program m size_le s 3
      sem_simp at s
      sem_split s with b
      exact ⟨_, by omega, s, fun _ => b0.symm⟩
    · have s := sem_of_after' permute program m size_le s 1
      sem_simp at s
      refine ⟨_, by omega, s, fun h => ?_⟩
      rw [h] at a16
      rw [a17, add_eq_right.mp a16.symm, zero_mul] at hc
      exact absurd hc zero_ne_one
  have hv := val_chunks (lt_of_in m hm a1m a3m a2 a0 (by decide))
    (lt_of_in m hm a4m a6m a5 a0 (by decide)) (lt_of_in m hm a13m a15m a14 a12 (by decide))
    a8 a9 a10 a11 h127
  have s := sem_of_after' permute program m size_le s {len(tail) + 1}
  sem_simp at s
  sem_split_mem s with c
{script}  exact ⟨_, by omega, s, by omega⟩

"""
    out += f"""/-- Where the function for each count is. -/
def pcs : List ℕ := [{lines([str(pc) for _, pc in fam], 2)}]

/-- **`assert_trailing_bits_are_zeros`, by its count**: it returns to its caller, and the
value's low bits are zero. -/
theorem trailing (hm : m.size ≤ 2 ^ 26) (b : ℕ) (hb : b < {len(fam)}) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨natToF (pcs.getD b 0), fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ (cell m (fp + 2)).val % 2 ^ b = 0 := by
  interval_cases b
"""
    for b, _ in fam:
        out += f"  · exact trailing_{b} permute m hm h\n"
    return out + f"\nend {namespace}.Trailing\n"


def indent(script, by):
    return "".join(" " * by + line + "\n" for line in script.splitlines())


def grinding(code, labels, namespace):
    """`fs_grinding(fs, bits)` (fiat_shamir.py): a chunk absorbed whose first sample has low
    bits zero, by the function of `assert_trailing_bits_are_zeros` for that count."""
    pc = dict(map(tuple, labels))["@function_fs_grinding"]
    callees = members(labels, "@function_assert_trailing_bits_are_zeros_bits=")
    # `bits == 0`: the state as it is
    assert code[pc:pc + 4] == [
        {"op": "add", "a": {"c": 0}, "c": m_(5), "res": m_(3)},
        {"op": "mul", "a": m_(5), "c": m_(6), "res": m_(7)},
        {"op": "add", "a": m_(8), "c": m_(7), "res": {"c": 1}},
        {"op": "mul", "a": m_(8), "c": m_(5), "res": {"c": 0}}]
    test = code[pc + 4]
    assert test["op"] == "jump" and test["cond"] == m_(7) and test["fp"] == {"fp": 0}
    zero = goto(code, pc + 5)
    assert code[zero:zero + 2] == [{"op": "add", "a": {"c": 0}, "c": m_(4), "res": m_(2)}, RETURN]
    # if not: a chunk absorbed, and the call by the count of bits
    path = run(code, test["dest"]["c"])
    facts = [c for kind, c in path if kind == "fact"]
    script, x = read(path)
    base = facts[11]["a"]["c"]
    pos = {"op": "poseidon", "half": False, "left": None, "permute": True}
    assert facts == [
        {"op": "deref", "s0": 2, "s1": 16, "res": m_(9)},
        {"op": "add", "a": {"c": 8}, "c": m_(9), "res": m_(10)},
        {"op": "add", "a": {"c": 0}, "c": m_(11), "res": {"c": 1}},
        {"op": "mul", "a": m_(11), "c": m_(12), "res": m_(13)},
        {"op": "add", "a": m_(14), "c": m_(13), "res": {"c": 1}},
        {"op": "mul", "a": m_(14), "c": m_(11), "res": {"c": 0}},
        {"op": "add", "a": {"c": 16}, "c": {"fp": 0}, "res": m_(15)},
        {**pos, "a": m_(2), "b": m_(9), "res": {"fp": 16}},
        {"op": "add", "a": {"c": 0}, "c": m_(10), "res": m_(32)},
        {"op": "deref", "s0": 15, "s1": 8, "res": m_(33)},
        {"op": "mul", "a": {"c": 4}, "c": m_(3), "res": m_(35)},
        {"op": "add", "a": {"c": base}, "c": m_(35), "res": m_(36)}], pc
    assert path[-1][1] == {"op": "jump", "cond": {"c": 1}, "dest": m_(36), "fp": {"fp": 0}}
    out = header(namespace, "Grinding", "`fs_grinding`: the proof of work", ["Trailing"])
    # the calls, and where they return: the duplex
    join = goto(code, code[base]["res"]["c"])
    for b, callee in callees:
        e = base + 4 * b
        ret = code[e]["res"]["c"]
        assert code[e:e + 4] == [
            {"op": "deref", "s0": 34, "s1": 0, "res": {"c": ret}},
            {"op": "deref", "s0": 34, "s1": 1, "res": {"fp": 0}},
            {"op": "deref", "s0": 34, "s1": 2, "res": m_(33)},
            {"op": "jump", "cond": {"c": 1}, "dest": {"c": callee}, "fp": m_(34)}], (b, e)
        assert goto(code, ret) == join, (b, e)
        out += f"""theorem call_{b} (hm : m.size ≤ 2 ^ 26) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨4 * natToF {b} + {base}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩ ∧ (cell m (fp + 33)).val % 2 ^ {b} = 0 := by
  rw [show (4 * natToF {b} + {base} : F) = {e} from by decide] at h
  have s := sem_of_after' permute program m size_le h 4
  sem_simp at s
  sem_split s with a
  obtain ⟨d', le, s, hz⟩ := Trailing.trailing_{b} permute m hm s
  rw [a0, a1] at s
  rw [a2] at hz
  have s := sem_of_after' permute program m size_le s 1
  sem_simp at s
  exact ⟨_, by omega, s, hz⟩

"""
    assert code[join:join + 6] == [
        {"op": "add", "a": {"c": 38}, "c": {"fp": 0}, "res": m_(37)},
        {**pos, "a": m_(15), "b": {"c": 8}, "res": {"fp": 38}},
        {"op": "deref", "s0": 15, "s1": 16, "res": m_(55)},
        {"op": "add", "a": {"c": 0}, "c": m_(55), "res": m_(54)},
        {"op": "add", "a": {"c": 0}, "c": m_(4), "res": m_(37)},
        RETURN], join
    cases = "".join(f"      · exact later (call_{b} permute m hm s) (by omega)\n" for b, _ in callees[1:])
    out += f"""/-- **`fs_grinding`**: it returns to its caller, the proof of work checked. The count of
bits is the caller's: one the table has. -/
theorem grinding (hm : m.size ≤ 2 ^ 26) (b : ℕ) (hb : b < {len(callees)}) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) (hbits : cell m (fp + 3) = natToF b) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Ground permute m b (cell m (fp + 2)) (cell m (fp + 4)) := by
  have s := sem_of_after' permute program m size_le h 5
  sem_simp at s
  sem_split s with a
  rw [← a0] at a1 a3
  have nz := nonzero_test a1 a2 a3
  rcases s with ⟨hc, s⟩ | ⟨hc, s⟩
  · have hx : cell m (fp + 3) = 0 := by
      by_contra hx
      exact zero_ne_one (hc.symm.trans (nz.2 hx))
    have hb0 : b = 0 :=
      natToF_inj (lt_trans hb (by decide)) (by decide) (hbits.symm.trans hx)
    subst hb0
    have s := sem_of_after' permute program m size_le s 3
    sem_simp at s
    sem_split s with z
    exact ⟨_, by omega, s, fun _ => z0.symm, fun h => absurd rfl h⟩
  · have hb0 : b ≠ 0 := fun h0 => by
      rw [h0] at hbits
      exact one_ne_zero (hc.symm.trans (nz.1 hbits))
    have h := s
{indent(script, 2)}    rw [{x[11]}, {x[10]}, hbits] at s
    obtain ⟨d', le, s, hz⟩ : ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩
        ∧ (cell m (fp + 33)).val % 2 ^ b = 0 := by
      interval_cases b
      · exact absurd rfl hb0
{cases}    have s := sem_of_after' permute program m size_le s 6
    sem_simp at s
    sem_split s with t
    rw [{x[6]}] at {x[9]} t1 t2
    refine ⟨_, by omega, s, fun h => absurd h hb0, fun _ => ⟨fp + 16, ?_, ?_, ?_, ?_⟩⟩
    · rw [{x[0]}]
      exact received_of permute m (k := 0) (C := fp + 16) ⟨{x[7]}, trivial⟩
        (by simp only [guest_code, Nat.reduceMul, add_zero])
        (by simpa only [guest_code, Nat.reduceMul, Nat.reduceAdd, {x[1]}] using {x[8]}) {x[0]}.symm
    · rw [{x[9]}]
      exact hz
    · rw [← t4, t0]
      exact pos_duplex permute m t1
    · rw [← t4, t0, t2]
      simpa only [guest_code] using t3
"""
    return out + f"\nend {namespace}.Grinding\n"


def operand(facts, o):
    """An operand's value, as the additions that define its cell give it: the Lean that `simp`
    with them (`closure`) leaves."""
    if "c" in o:
        return str(o["c"])
    if "fp" in o:
        return f"fp + {o['fp']}"
    by = {c["res"]["m"]: c for c in facts if c["op"] == "add" and "m" in c["res"]}
    base, off = o["m"], 0
    while base in by:
        c = by[base]
        off += c["a"]["c"]
        if c["c"] == {"fp": 0}:
            return f"fp + {off}"
        base = c["c"]["m"]
    return f"cell m (fp + {base})" + (f" + {off}" if off else "")


class Cells(dict):
    """The cells of a frame by offset, which of them were asked for being kept."""

    def __init__(self, cells):
        super().__init__(cells)
        self.used = []

    def __getitem__(self, i):
        if i not in self.used:
            self.used.append(i)
        return super().__getitem__(i)


def entries(code, name, base, stride, callees, spec, hyps=lambda k: "", special=None,
            late=lambda k: ""):
    """The entries of a table of calls (`match_range` over calls of a family's functions, the
    `k`-th at `base + stride * k`), each a theorem `name_k`: the function is called, by its
    theorem (`callees`), and what that says (`spec`, of `k` and the frame's cells) holds of
    the caller's cells when the run is where the entries all go. Returns the Lean, that
    address, and the caller's cells for the function's. `special` are entries that call
    nothing, by their value: what closes the proof, of the facts and their names. `late` are
    what an entry assumes of its frame, after the run."""
    if callees:
        # where they go: after the first's call returns
        first = pc = base + stride * min(callees)
        while code[pc]["op"] != "jump":
            pc += 1
        pc = next(c["res"]["c"] for c in reversed(code[first:pc])
                  if c["op"] == "deref" and c["s1"] == 0 and c["s0"] == code[pc]["fp"]["m"])
        while goto(code, pc) is None:
            pc += 1
        join = goto(code, pc)
    else:  # or where the first, which calls nothing, jumps; or where the function returns
        pc = base + stride * min(special)
        while code[pc]["op"] != "jump":
            pc += 1
        join = goto(code, pc)
        if join is None:
            ends = []
            run(code, base + stride * min(special), ends=ends)
            join, = ends
    out, mapped = "", None
    for k in sorted(callees):
        e = base + stride * k
        path = run(code, e, until=join)
        facts = [c for kind, c in path if kind == "fact"]
        said = []
        script, x = read(path, {call["to"]: callees[k] for kind, call in path if kind == "call"},
                         said)
        (t, hyp), = said
        frame = path[t][1]["frame"]
        cells_ = Cells({c["s1"]: operand([], c["res"]) for c in facts
                        if c["op"] == "deref" and c["s0"] == frame and c["s1"] >= 2})
        wrote = {c["s1"]: x[j] for j, c in enumerate(facts)
                 if c["op"] == "deref" and c["s0"] == frame}
        statement = spec(k, cells_)
        assert mapped in (None, dict(cells_)), (name, k)
        mapped = dict(cells_)
        out += f"""theorem {name}_{k} {hyps(k)}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{stride} * natToF {k} + {base}, fp⟩){late(k)} :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩
      ∧ {statement} := by
  rw [show ({stride} * natToF {k} + {base} : F) = {e} from by decide] at h
{script}{f"  rw [{lines([wrote[i] for i in cells_.used], 4)}] at {hyp}{chr(10)}" if cells_.used else ""}  exact ⟨_, by omega, s, {hyp}⟩

"""
    for k, close in sorted((special or {}).items()):
        e = base + stride * k
        path = run(code, e, until=join)
        script, x = read(path)
        out += f"""theorem {name}_{k} {hyps(k)}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{stride} * natToF {k} + {base}, fp⟩){late(k)} :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩
      ∧ {spec(k, mapped)} := by
  rw [show ({stride} * natToF {k} + {base} : F) = {e} from by decide] at h
{script}{close([c for kind, c in path if kind == "fact"], x)}
"""
    return out, join, mapped


def table(code, pc, name, doc, callees, spec, hyps=lambda k: [], special=None, skip=0,
          final=None, late=lambda k: []):
    """A function that is a table of calls by one of its arguments (`match_range`), `callees`
    by that argument's value, each with what its theorem is applied to and `hyps`: the
    assumptions it takes, (name, statement) each. The theorem `name`: the function returns,
    `spec` holding of its cells, if the argument is one the table has. The table is after
    `skip` instructions, whose facts are `a0, ..`; `final` is then what the theorem says, by
    the count, and its proof from `hr`: what the entries say. `late` are assumptions on the
    frame, by the argument's value."""
    start, pc = pc, pc + skip
    stride, base, arg = code[pc]["a"]["c"], code[pc + 1]["a"]["c"], code[pc]["c"]["m"]
    a, b = code[pc]["res"], code[pc + 1]["res"]
    final = final or (lambda k: (spec(k, cells_), "hr"))
    assert code[pc:pc + 3] == [
        {"op": "mul", "a": {"c": stride}, "c": m_(arg), "res": a},
        {"op": "add", "a": {"c": base}, "c": a, "res": b},
        {"op": "jump", "cond": {"c": 1}, "dest": b, "fp": {"fp": 0}}], pc
    ks = sorted(set(callees) | set(special or {}))
    assert ks == list(range(ks[0], ks[-1] + 1)), name

    def binders(hs):
        return "".join(f"({n} : {t}) " for n, t in hs)

    text, join, cells_ = entries(code, f"{name}_entry", base, stride, callees, spec,
                                 lambda k: binders(hyps(k)), special,
                                 lambda k: "".join(f" ({n} : {t})" for n, t in late(k)))
    assert code[join] == RETURN, (name, join)
    every = list(dict.fromkeys(h for k in ks for h in hyps(k)))
    after = "".join(f" ({n} : {t})" for n, t in dict.fromkeys(h for k in ks for h in late(k)))
    cases = "".join(f"    · exact later ({name}_entry_{k} permute m"
                    f"{''.join(' ' + n for n, _ in hyps(k))} s"
                    f"{''.join(' ' + n for n, _ in late(k))}) (by omega)\n" for k in ks)
    return text + f"""/-- {doc} -/
theorem {name} {binders(every)}(k : ℕ) {f'(hlo : {ks[0]} ≤ k) ' if ks[0] else ''}(hk : k < {ks[-1] + 1})
    {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{start}, fp⟩)
    (harg : cell m (fp + {arg}) = natToF k){after} :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ {final("k")[0]} := by
  have s := sem_of_after' permute program m size_le h {3 + skip}
  sem_simp at s
  sem_split s with a
  rw [a{skip + 1}, a{skip}, harg] at s
  obtain ⟨d', le, s, hr⟩ : ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩
      ∧ {spec("k", cells_)} := by
    interval_cases k
{cases}  replace s := sem_of_after' permute program m size_le s 1
  sem_simp at s
  sem_split s with r
  exact ⟨_, by omega, s, {final("k")[1]}⟩

"""


def sumcheck(code, labels, namespace):
    """`sumcheck_verify_reversed_helper_const(fs, n_steps, claimed_sum, degree, challenges)`
    (whir.py): the rounds of a sumcheck, unrolled."""
    prefix = "@function_sumcheck_verify_reversed_helper_const_n_steps="
    fam = sorted((int(deg), int(k), pc) for name, pc in labels if name.startswith(prefix)
                 for k, deg in [name[len(prefix):].split("_degree=")])
    callees = {pc: (f"Receive.receive_{c} permute m", False)
               for c, pc in members(labels, "@function_fs_receive_chunks_n_chunks=")}
    out = header(namespace, "Sumcheck", "`sumcheck_verify_reversed_helper_const`: the rounds of "
                 "a sumcheck, a function by count and degree", ["Receive"], ["Guest.Sumcheck"])
    for deg, k, pc in fam:
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        at = {t: i for i, t in enumerate(t for t, (kind, _) in enumerate(path) if kind == "fact")}
        said, pieces = [], []
        script, x = read(path, callees, said, pieces)
        ones = "(hones : Ones m) (h32 : ef m 32 = 1) " if k else ""
        out += f"""theorem sumcheck_{deg}_{k} {ones}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Rounds permute m {deg} {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 5))
        (cell m (fp + 6)) (cell m (fp + 4)) := by
"""
        if k == 0:
            out += script
            assert facts == [{"op": "add", "a": {"c": 0}, "c": m_(5), "res": m_(2)},
                             {"op": "add", "a": {"c": 0}, "c": m_(6), "res": m_(3)}], pc
            out += f"  exact ⟨_, by omega, s, {x[0]}.symm, {x[1]}.symm⟩\n\n"
            continue
        assert len(said) == k, (deg, k)
        chunks = (5 * (deg + 1) + 7) // 8
        fs, target = "cell m (fp + 2)", "cell m (fp + 3)"
        rounds = []  # of each: the facts it ends at, its proof, the facts its proof rewrites by
        for i, (t, hyp) in enumerate(said):
            frame = path[t][1]["frame"]
            assert callees[path[t][1]["to"]][0] == f"Receive.receive_{chunks} permute m"
            # the state passed, the one after the chunks, and where the chunks are
            lo = at[next(u for u in range(t + 1, len(path)) if path[u][0] == "fact")]
            hi = at[max(u for u in at if u < said[i + 1][0])] + 1 if i + 1 < k else len(facts)
            arg = max(j for j in range(lo) if facts[j]["op"] == "deref"
                      and (facts[j]["s0"], facts[j]["s1"]) == (frame, 2))
            assert operand(facts, facts[arg]["res"]) == fs, (deg, k, i)
            for j, s1 in ((lo, 3), (lo + 1, 4)):
                assert facts[j]["op"] == "deref" and (facts[j]["s0"], facts[j]["s1"]) == (frame, s1)
            new, c = facts[lo]["res"]["m"], facts[lo + 1]["res"]["m"]
            pad = list(range(5 * (deg + 1), 8 * chunks))
            assert facts[lo + 2:lo + 2 + len(pad)] == [
                {"op": "deref", "s0": c, "s1": off, "res": {"c": 0}} for off in pad], (deg, k, i)
            ext = [j for j in range(lo, hi) if facts[j]["op"] == "ext"]
            assert len(ext) == 2 * deg + 3, (deg, k, i)
            val = [{o: operand(facts, facts[j][o]) for o in ("a", "b", "res")} for j in ext]
            shape = [(facts[j]["kind"], facts[j]["size"], facts[j]["be"]) for j in ext]
            coeffs, rate = f"cell m (fp + {c})", f"cell m (fp + {new}) + 8"
            # the values at zero and one, Horner's rule from the highest, the challenge
            assert shape == [("dot", deg + 1, True), ("add", 1, False)] \
                + [("dot", 1, False), ("add", 1, False)] * deg + [("dot", 1, False)], (deg, k, i)
            assert (val[0]["a"], val[0]["b"]) == ("37", coeffs) and "fp" in facts[ext[0]]["res"]
            assert val[1] == {"a": val[0]["res"], "b": coeffs, "res": target}, (deg, k, i)
            acc = f"{coeffs} + {5 * deg}"
            for j in range(deg - 1, -1, -1):
                dot, add = val[2 + 2 * (deg - 1 - j)], val[3 + 2 * (deg - 1 - j)]
                assert (dot["a"], dot["b"]) == (acc, rate), (deg, k, i, j)
                assert (add["a"], add["b"]) == (dot["res"], coeffs + (f" + {5 * j}" if j else ""))
                acc = add["res"]
            left = 5 * (k - 1 - i)
            written = "cell m (fp + 4)" + (f" + {left}" if left else "")
            assert val[-1] == {"a": rate, "b": "32", "res": written}, (deg, k, i)
            proof, by = f"  rw [{x[arg]}, {x[lo]}, {x[lo + 1]}] at {hyp}\n", {arg}
            for j in ext[1:]:
                eqs = closure(facts, cells(facts[j]))
                by.update(eqs)
                if eqs:
                    rules = lines([x[e] for e in eqs] + ["guest_code"], 4)
                    proof += f"  simp only [{rules}] at {x[j]}\n"
            zeros = ", ".join(x[lo + 2 + j] for j in range(len(pad)))
            horner = ".zero m"
            for j in range(deg):
                dot, add = x[ext[2 + 2 * (deg - 1 - j)]], x[ext[3 + 2 * (deg - 1 - j)]]
                if j == 0:
                    add = f"(by simpa only [guest_code, Nat.reduceMul, add_zero] using {add})"
                horner = f".succ m {dot} {add}\n        ({horner})"
            proof += f"""  have r{i} : Round permute m {deg} ({fs}) ({target}) (cell m (fp + {new})) ({acc})
      ({written}) :=
    round_of permute m hones h32 (by decide) {hyp} rfl
      (by intro i h1 h2; interval_cases i; exacts [{zeros}]) {x[ext[0]]} {x[ext[1]]}
      ({horner}) {x[ext[-1]]}
"""
            rounds.append((hi, proof, by, hyp))
            fs, target = f"cell m (fp + {new})", acc
        assert (fs, operand(facts, m_(6))) == ("cell m (fp + 5)", target), (deg, k)
        last = closure(facts, [6])
        seen, cut = 0, 0
        for i, (hi, proof, _, hyp) in enumerate(rounds):
            # read as far as the round goes, prove it, and forget what no later proof uses
            while seen < len(pieces) and (seen == 0 or pieces[seen - 1][0] <= max(
                    u for u in at if at[u] < hi)):
                out += pieces[seen][1]
                seen += 1
            later = set(last).union(*[by for _, _, by, _ in rounds[i + 1:]])
            gone = [x[j] for j in range(cut, hi) if j not in later] + [hyp]
            out += proof + f"  clear {lines(gone, 4, sep='')}\n"
            cut = hi
        out += "".join(text for _, text in pieces[seen:])
        rules = lines([x[e] for e in last] + ["guest_code"], 4)
        rounds = lines([f"_, _, r{i}" for i in range(k)] + ["rfl", "rfl"], 4)
        out += f"""  refine ⟨_, by omega, s, ?_⟩
  simp only [Rounds, Nat.reduceMul, add_zero, {rules}]
  exact ⟨{rounds}⟩

"""
    # by degree, the function that calls them from a table, by the count of rounds
    for deg in sorted({deg for deg, _, _ in fam}):
        pc = dict(map(tuple, labels))[f"@function_sumcheck_verify_reversed_helper_degree={deg}"]
        ks = [k for d, k, _ in fam if d == deg]

        def spec(k, c):
            return (f"Rounds permute m {deg} {k} ({c[2]}) ({c[3]})\n"
                    f"        ({c[5]}) ({c[6]}) ({c[4]})")

        out += table(
            code, pc, f"rounds_{deg}", f"**`sumcheck_verify_reversed_helper`, of degree {deg}**: "
            "it returns to its caller, the\nrounds checked. Their count is the caller's: one the "
            "table has.",
            {k: (f"sumcheck_{deg}_{k} permute m{' hones h32' if k else ''}", True) for k in ks},
            spec, lambda k: [("hones", "Ones m"), ("h32", "ef m 32 = 1")] if k else [])
    return out + f"end {namespace}.Sumcheck\n"


def leaves(code, labels, namespace, family, doc, prefix, name, spec, close, one=lambda n: True,
           frame=True):
    """A family of functions that call nothing and branch nowhere, by their constant `n`:
    `name_n` says `spec(n)` when it returns, proved from the run's facts by `close(n, facts,
    names)`. `one(n)`: whether the proof needs the extension field's one that `main` lays.
    `frame`: the result is where the first instruction says, in the frame."""
    out = header(namespace, family, doc, (), ["Guest.Arith"])
    for n, pc in members(labels, prefix):
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        assert len(facts) + 1 == len(path), (prefix, n)
        script, x = read(path)
        out += f"""theorem {name}_{n} {'(h32 : ef m 32 = 1) ' if one(n) else ''}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ {spec(n)} := by
{script}  refine ⟨_, by omega, s, ?_⟩
{f'  rw [{x[0]}]{chr(10)}' if frame else ''}{close(n, facts, x)}
"""
    return out + f"end {namespace}.{family}\n"


FRAME = {"op": "add", "a": {"c": 4}, "c": {"fp": 0}, "res": m_(3)}  # `res = Array(…)`, at fp + 4


def dot(a, b, res):
    return {"op": "ext", "size": 1, "be": False, "kind": "dot", "a": a, "b": b, "res": res}


def chain(n, lo, names, bound, simp):
    """The proof of a lemma's `∀ i, lo ≤ i → i + 1 < n → …` from the facts named, one each."""
    if not names:
        return f"(by intro i {'h1 ' if lo else ''}h2; omega)"
    if len(names) == 1:
        return f"""(by
      intro i {'h1 ' if lo else ''}h2
      obtain rfl : i = {lo} := by omega
      simpa only [{simp}] using {names[0]})"""
    return f"""(by
      intro i {'h1 ' if lo else ''}h2
      have h3 : i < {bound} := by omega
      interval_cases i
      all_goals simp only [{simp}]
      exacts [{lines(names, 8).strip()}])"""


def powers(code, labels, namespace):
    """`powers_const(alpha, n)` (utils.py)."""
    def close(n, facts, x):
        fp = lambda i: {"fp": 4 + 5 * i}
        assert facts == [FRAME, dot({"c": 32}, {"c": 32}, fp(0))] + (
            [dot(m_(2), {"c": 32}, fp(1))] if n > 1 else []) + [
            dot(fp(i), fp(1), fp(i + 1)) for i in range(1, n - 1)], n
        first = (f"(fun _ => by simpa only [guest_code, Nat.reduceMul] using {x[2]})" if n > 1
                 else "(fun h => absurd h (by decide))")
        return f"""  exact powers_of m h32 (by simpa only [guest_code, Nat.reduceMul] using {x[1]})
    {first}
    {chain(n, 1, x[3:], n - 1, "guest_code, Nat.reduceMul, Nat.reduceAdd")}
"""
    return leaves(code, labels, namespace, "Powers", "`powers_const`: the powers of an extension "
                  "element, a function by their count", "@function_powers_const_n=", "powers",
                  lambda n: f"Powers m {n} (cell m (fp + 2)) (cell m (fp + 3))", close)


def expand(code, labels, namespace):
    """`expand_from_univariate_base_const(alpha, n)` and `expand_from_univariate_ext_const`
    (utils.py)."""
    def base(n, facts, x):
        assert facts == [FRAME, {"op": "add", "a": {"c": 0}, "c": m_(2), "res": m_(4)}] + [
            {"op": "mul", "a": m_(4 + i), "c": m_(4 + i), "res": m_(5 + i)}
            for i in range(n - 1)], n
        return f"""  exact squares_of m (by simpa only [guest_code] using {x[1]})
    {chain(n, 0, x[2:], n - 1, "guest_code, Nat.reduceAdd")}
"""

    def ext(n, facts, x):
        fp = lambda i: {"fp": 4 + 5 * i}
        assert facts == [FRAME, dot(m_(2), {"c": 32}, fp(0))] + [
            dot(fp(i), fp(i), fp(i + 1)) for i in range(n - 1)], n
        return f"""  exact squaresE_of m h32 (by simpa only [guest_code, Nat.reduceMul] using {x[1]})
    {chain(n, 0, x[2:], n - 1, "guest_code, Nat.reduceMul, Nat.reduceAdd")}
"""
    out = leaves(code, labels, namespace, "Expand", "`expand_from_univariate_*_const`: an element "
                 "squared again and again, a function by count", "@function_expand_from_univariate_"
                 "base_const_n=", "base", lambda n: f"Squares m {n} (cell m (fp + 2)) (cell m (fp + 3))",
                 base, lambda n: False)
    more = leaves(code, labels, namespace, "Expand", "", "@function_expand_from_univariate_ext_const"
                  "_n=", "ext", lambda n: f"SquaresE m {n} (cell m (fp + 2)) (cell m (fp + 3))", ext)
    out = out[:out.rindex("end ")] + more[more.index("theorem ", more.index("theorem size_le") + 8):]
    ns = [n for n, _ in members(labels, "@function_expand_from_univariate_ext_const_n=")]
    return out[:out.rindex("end ")] + table(
        code, dict(map(tuple, labels))["@function_expand_from_univariate_ext"], "expand_ext",
        "**`expand_from_univariate_ext`**: it returns to its caller, the squares laid. Their "
        "count is the\ncaller's: one the table has.",
        {n: (f"ext_{n} permute m h32", True) for n in ns},
        lambda n, c: f"SquaresE m {n} ({c[2]}) ({c[3]})",
        lambda n: [("h32", "ef m 32 = 1")]) + f"end {namespace}.Expand\n"


def decompose(code, labels, namespace):
    """`checked_decompose_bits_small_value_const(to_decompose, n_bits)` (utils.py): the bits
    are a hint, each checked to be one, and their sum to be the value."""
    def close(n, facts, x):
        def bit(i, aux):  # `b * (1 - b) == 0` of the bit at index `i`
            return [{"op": "add", "a": m_(aux), "c": m_(4 + i), "res": {"c": 1}},
                    {"op": "mul", "a": m_(4 + i), "c": m_(aux), "res": {"c": 0}}]
        want, total, aux = [FRAME] + bit(n - 1, 4 + n), 4 + n - 1, 4 + n + 1
        for i in range(1, n):
            want += bit(n - 1 - i, aux) + [
                {"op": "mul", "a": {"c": 2 ** i}, "c": m_(4 + n - 1 - i), "res": m_(aux + 1)},
                {"op": "add", "a": m_(total), "c": m_(aux + 1), "res": m_(aux + 2)}]
            total, aux = aux + 2, aux + 3
        assert facts == want + [{"op": "add", "a": {"c": 0}, "c": m_(2), "res": m_(total)}], n
        out = f"  have b0 := Dec.one {x[1]} {x[2]}\n"
        for i in range(1, n):
            out += f"  have b{i} := Dec.cons {i} b{i - 1} rfl {' '.join(x[4 * i - 1:4 * i + 3])}\n"
        raw = lines([f"cell m (fp + 4 + natToF {i})" for i in range(n)], 4).strip()
        return f"""{out}  show Dec [{raw}] (cell m (fp + 2))
  simpa only [guest_code] using b{n - 1}.of_eq {x[-1]}
"""
    return leaves(code, labels, namespace, "Decompose", "`checked_decompose_bits_small_value_"
                  "const`: a value by its bits, a function by their count",
                  "@function_checked_decompose_bits_small_value_const_n_bits=", "decompose",
                  lambda n: f"Dec (cells m (cell m (fp + 3)) {n}) (cell m (fp + 2))", close,
                  lambda n: False)


def below(names, simp):
    """The proof of a lemma's `∀ i < k, …` from the facts named, one each."""
    if len(names) == 1:
        return f"""(by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa only [{simp}] using {names[0]})"""
    return f"""(by
      intro i hi
      interval_cases i
      all_goals simp only [{simp}]
      exacts [{lines(names, 8).strip()}])"""


def eqmle(code, labels, namespace):
    """`compute_eq_mle_extension(point, n)` (utils.py): the table of `eq(point, ·)`, a tree of
    tables by count of coordinates, each from the one before."""
    def close(n, facts, x):
        def at(i):  # the tree's `i`-th element
            return {"fp": 5 + 5 * i}
        ret, = [j for j, f in enumerate(facts) if f["res"] == m_(3)]
        assert facts[0] == {"op": "add", "a": {"c": 5}, "c": {"fp": 0}, "res": m_(4)}
        assert facts[1] == dot({"c": 32}, {"c": 32}, at(0))
        assert facts[ret] == {"op": "add", "a": {"c": 5 * (2 ** n - 1)}, "c": m_(4), "res": m_(3)}
        rest = iter(j for j in range(2, len(facts)) if j != ret)
        out = (f"  have t0 := eq_level_zero m h32 (a := fp + 5)\n"
               f"    (by simpa only [guest_code, Nat.reduceMul] using {x[1]})\n")
        copies = []  # where each level's coordinate is copied in the frame, the last first
        for s in range(n):
            j, k = n - 1 - s, 2 ** s  # the coordinate, and the size of the table there is
            src = m_(2)
            if j:
                a = next(rest)
                src = facts[a]["res"]
                assert facts[a] == {"op": "add", "a": {"c": 5 * j}, "c": m_(2), "res": src}, (n, s)
            c = next(rest)
            p = facts[c]["res"]
            assert facts[c] == dot(src, {"c": 32}, p), (n, s)
            muls, adds = [], []
            for i in range(k):
                mul, add = next(rest), next(rest)
                old, hi, lo = at(k - 1 + i), at(2 * k - 1 + k + i), at(2 * k - 1 + i)
                assert facts[mul] == dot(p, old, hi), (n, s, i)
                assert facts[add] == {**dot(hi, lo, old), "kind": "add"}, (n, s, i)
                muls.append(x[mul])
                adds.append(x[add])
            simp = "guest_code, Nat.reduceMul, Nat.reduceAdd"
            copies.insert(0, f"ef m (fp + {p['fp']})")
            # (the facts are used as they are, of the copy: to rewrite a hypothesis takes
            # those after it out of the context and back)
            out += f"""  have p{s} : ef m (fp + {p['fp']}) = ef m (cell m (fp + 2) + natToF (5 * {j})) := by
    simpa only [guest_code, Nat.reduceMul, {x[a] if j else 'add_zero'}, h32, mul_one] using {x[c]}
  have t{s + 1} : efs m (fp + {5 + 5 * (2 * k - 1)}) {2 * k} = eqTable [{', '.join(copies)}] :=
    eq_level m (ef m (fp + {p['fp']})) t{s}
      {below(muls, simp)}
      {below(adds, simp)}
"""
        assert next(rest, None) is None, n
        return out + f"""  rw [{', '.join(f'p{s}' for s in range(n))}] at t{n}
  rw [{x[ret]}, {x[0]}]
  simp only [guest_code]
  exact t{n}
"""
    out = leaves(code, labels, namespace, "EqMle", "`compute_eq_mle_extension`: the table of "
                 "`eq(point, ·)`, a function by count of coordinates",
                 "@function_compute_eq_mle_extension_n=", "eq_mle",
                 lambda n: f"EqTable m {n} (cell m (fp + 2)) (cell m (fp + 3))", close,
                 frame=False)

    def none(facts, x):  # no coordinate: the table is the one `main` lays down
        assert facts == [{"op": "add", "a": {"c": 0}, "c": facts[0]["c"], "res": {"c": 32}}]
        return f"""  refine ⟨_, by omega, s, ?_⟩
  rw [← {x[0]}]
  exact eq_level_zero m h32 (by show ef m 32 = ef m 32 * ef m 32; rw [h32, mul_one])
"""
    ns = [n for n, _ in members(labels, "@function_compute_eq_mle_extension_n=")]
    return out[:out.rindex("end ")] + table(
        code, dict(map(tuple, labels))["@function_compute_eq_mle_extension_dynamic"], "eq_mle",
        "**`compute_eq_mle_extension_dynamic`**: it returns to its caller, the table laid. The "
        "count of\ncoordinates is the caller's: one the table has.",
        {n: (f"eq_mle_{n} permute m h32", True) for n in ns},
        lambda n, c: f"EqTable m {n} ({c[2]}) ({c[3]})", lambda n: [("h32", "ef m 32 = 1")],
        {0: none}) + f"end {namespace}.EqMle\n"


def nextmle(code, labels, namespace):
    """`next_mle_const(x, y, n)` (utils.py): the prefixes' `eq`, the suffixes' products of
    `x (1 - y)`, the sum of the carries between them, and the product of all. The facts are
    of extension elements at pointers the frame holds: each is rewritten to be of addresses,
    then the ones a pass goes through are put into the one that is of its arrays."""
    out = header(namespace, "NextMle", "`next_mle_const`: the successor's multilinear "
                 "extension, a function by count of coordinates", (), ["Guest.Arith"])
    for n, pc in members(labels, "@function_next_mle_const_n="):
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        assert len(facts) + 1 == len(path), n
        script, x = read(path)
        ptr = {}  # a cell of the frame that holds a pointer: the address, and the rule for it
        for j, f in enumerate(facts):
            if f["op"] != "add":
                continue
            if "c" in f["res"]:  # `cell == v`
                assert f["a"] == {"c": 0}, (n, j)
                ptr[f["c"]["m"]] = (str(f["res"]["c"]), "← " + x[j])
            elif f["c"] == {"fp": 0}:
                ptr[f["res"]["m"]] = (f"fp + {f['a']['c']}", x[j])
            else:
                assert f["c"] in (m_(2), m_(3)), (n, j)
                ptr[f["res"]["m"]] = (f"cell m (fp + {f['c']['m']}) + {f['a']['c']}", x[j])

        def addr(o):
            if "fp" in o:
                return f"fp + {o['fp']}", None
            if "c" in o:
                return str(o["c"]), None
            return ptr.get(o["m"], (f"cell m (fp + {o['m']})", None))

        dots, sums, eqs, minus = {}, {}, {}, {}  # by the address of what a fact defines
        rules = {}  # of a fact: the rules for the pointers it is of
        for j, f in enumerate(facts):
            if f["op"] != "ext":
                assert f["op"] == "add", (n, j)
                continue
            (a, ra), (b, rb), (res, rr) = addr(f["a"]), addr(f["b"]), addr(f["res"])
            rules[j] = list(dict.fromkeys(r for r in (ra, rb) if r))
            if f["kind"] == "dot":
                assert (f["size"], f["be"], rr) == (1, False, None), (n, j)
                dots[res] = (j, a, b)
            elif f["kind"] == "eq":
                assert rr is None, (n, j)
                eqs[res] = (j, a, b, f["size"], f["be"])
            elif res == "32":  # `1 - a`, at `b`
                script += (f"  have p{j} := {x[j]}\n  rw [{', '.join(rules[j] + [rr])}] at p{j}\n"
                           f"  have o{j} : ef m ({b}) = 1 - ef m ({a}) :=\n"
                           f"    eq_sub_of_add_eq' (p{j}.symm.trans h32)\n")
                minus[b] = (f"o{j}", a)
            else:
                assert rr is None, (n, j)
                sums[res] = (j, a, b)

        def fold(target, subs):
            """One `rw`: the facts `subs` put into the fact `target`, one after the other, the
            pointers each is of resolved as they come. (One of `minus` is of addresses.)"""
            by = list(rules[target])
            for sub in subs:
                by += [sub] if isinstance(sub, str) else [x[sub]] + rules[sub]
            # (a copy, last in the context: rewriting a hypothesis takes those after it out)
            return f"  have q{target} := {x[target]}\n  rw [{', '.join(by)}] at q{target}\n"

        def coord(base, i):
            return f"cell m (fp + {base})" + (f" + {5 * i}" if i else "")
        (ln, _, _), = [v for res, v in dots.items() if v[1:] == ("32", "32") and res != "fp + 5"]
        lb = facts[ln]["res"]["fp"] - 5 * n
        assert facts[0] == dot({"c": 32}, {"c": 32}, {"fp": 5}), n
        ps, ls, ss = [], [], []
        for i in range(n):  # the prefixes: `eq_prefix[i + 1] = eq_prefix[i] * eq(x[i], y[i])`
            mul, a, e = dots[f"fp + {10 + 5 * i}"]
            eq, ex, ey, size, be = eqs[e]
            assert (a, ex, ey, size, be) == (f"fp + {5 + 5 * i}", coord(2, i), coord(3, i), 1,
                                             False), (n, i)
            script += fold(mul, [eq])
            ps.append(f"q{mul}")
        for i in range(n):  # the suffixes: `low[i] = low[i + 1] * (x[i] * (1 - y[i]))`
            mul, a, w = dots[f"fp + {lb + 5 * i}"]
            xw, wx, o = dots[w]
            assert (a, wx, minus[o][1]) == (f"fp + {lb + 5 * i + 5}", coord(2, i), coord(3, i)), i
            script += fold(mul, [xw, minus[o][0]])
            ls.append(f"q{mul}")
        (last, total, prod), = [v for res, v in sums.items() if res == ptr[4][0]]
        at = [total]
        for i in range(n - 1, -1, -1):  # the sum, from its last term
            add, before, t = sums[at[0]]
            tm, ec, low = dots[t]
            em, pre, c = dots[ec]
            cm, o, y = dots[c]
            assert (low, pre, y, minus[o][1]) == (f"fp + {lb + 5 * i + 5}", f"fp + {5 + 5 * i}",
                                                  coord(3, i), coord(2, i)), (n, i)
            script += fold(add, [tm, em, cm, minus[o][0]])
            ss.insert(0, f"q{add}")
            at.insert(0, before)
        assert at[0] == "8", n
        pp, px, py = dots[prod]
        prods = []
        for p, base in ((px, 2), (py, 3)):
            j, a, b, size, be = eqs[p]
            assert (a, b, size, be) == ("37", coord(base, 0), n, True), n
            prods.append(x[j] if n > 1 else f"(by rw [extVal_one]; exact {x[j]})")
        assert not rules[pp] and not rules[last], n
        simp = "guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero"
        out += f"""theorem next_mle_{n} (hones : Ones m) (h32 : ef m 32 = 1) (h8 : ef m 8 = 0) {{n d : ℕ}}
    {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ NextMle m {n} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}  refine ⟨_, by omega, s, ?_⟩
  rw [{ptr[4][1]}]
  exact next_mle_of m hones h32 h8 (by decide) (by decide) (pb := fp + 5) (lb := fp + {lb})
    [{lines(at, 6).strip()}]
    (by simpa only [guest_code, Nat.reduceMul] using {x[0]})
    {below(ps, simp)}
    (by simpa only [guest_code, Nat.reduceMul] using {x[ln]})
    {below(ls, simp)}
    rfl
    {below(ss, simp + ", List.getD_cons_succ, List.getD_cons_zero")}
    {prods[0]} {prods[1]} {x[pp]} {x[last]}

"""
    ns = [n for n, _ in members(labels, "@function_next_mle_const_n=")]
    every = [("hones", "Ones m"), ("h32", "ef m 32 = 1"), ("h8", "ef m 8 = 0")]
    return out + table(
        code, dict(map(tuple, labels))["@function_next_mle"], "next_mle",
        "**`next_mle`**: it returns to its caller, with the successor's extension at the two "
        "points. The\ncount of coordinates is the caller's: one the table has.",
        {n: (f"next_mle_{n} permute m hones h32 h8", True) for n in ns},
        lambda n, c: f"NextMle m {n} ({c[2]}) ({c[3]}) ({c[4]})", lambda n: every
    ) + f"end {namespace}.NextMle\n"


def absorbed(facts, x, sp, dp, tag=""):
    """Chunks absorbed one after another (`absorb_n_hashes_const`'s unrolled loop), from where
    the cell `dp` says into the half state where the cell `sp` says, the states in a row:
    as many of the facts as are of it. Returns the Lean that says so (`{tag}ha`, a
    `HalfAbsorbed`, and `{tag}e..`: where each pointer's cell is), the count of chunks, the
    cells of the last state and of the pointer after the last chunk read, and how many facts
    it took."""
    at, pos, script, used = {sp: (sp, 0), dp: (dp, 0)}, [], "", 0
    for j, f in enumerate(facts):
        i = 8 * len(pos)
        if f and f["op"] == "add" and f["a"] == {"c": 8} and f["c"].get("m") in at \
                and "m" in f["res"] and f["res"]["m"] not in at:  # a pointer, eight cells on
            src, k = f["c"]["m"], f["res"]["m"]
            base, off = at[src]
            at[k] = (base, off + 8)
            script += (f"  have {tag}e{k} : cell m (fp + {k}) = cell m (fp + {base}) + {off + 8} := by\n"
                       f"    simpa only [{tag}e{src}, guest_code] using {x[j]}\n" if off else
                       f"  have {tag}e{k} := {x[j]}\n")
        elif f and f["op"] == "poseidon" and (f["half"], f["left"], f["permute"]) == (True, None, True) \
                and [at.get(f[o].get("m")) for o in ("a", "b", "res")] == [(sp, i), (dp, i), (sp, i + 8)]:
            rules = ", ".join(f"{tag}e{f[o]['m']}" for o in ("a", "b", "res") if at[f[o]["m"]][1])
            script += f"  have {tag}q{j} := {x[j]}\n  rw [{rules}] at {tag}q{j}\n"
            pos.append(f"{tag}q{j}")
        else:
            break
        used = j + 1
    n = len(pos)
    assert n, "nothing absorbed"
    last = {v: k for k, v in at.items()}
    script += f"""  have {tag}ha : HalfAbsorbed permute m {n} (cell m (fp + {sp})) (cell m (fp + {dp}))
      (cell m (fp + {last[sp, 8 * n]})) :=
    halfAbsorbed_of permute m (by simpa only [guest_code, Nat.reduceMul] using {tag}e{last[sp, 8 * n]})
    {below(pos, "guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero")}
"""
    return script, n, last[sp, 8 * n], last.get((dp, 8 * n)) or last[dp, 8 * n - 8], used


def absorb(code, labels, namespace):
    """`absorb_n_hashes_const(n, sp, dp)` (hashing.py): chunks of eight cells absorbed into a
    half state, the states in a row after the first."""
    out = header(namespace, "Absorb", "`absorb_n_hashes_const`: digests absorbed into a half "
                 "state, a function by count")
    for n, pc in members(labels, "@function_absorb_n_hashes_const_n="):
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        assert len(facts) + 1 == len(path), n
        script, x = read(path)
        if n == 0:
            assert facts == [{"op": "add", "a": {"c": 0}, "c": m_(4), "res": m_(2)}]
            close = (f"halfAbsorbed_of permute m\n    (by simpa only [guest_code, Nat.reduceMul, "
                     f"add_zero] using {x[0]}.symm)\n"
                     "    (fun j hj => absurd hj (Nat.not_lt_zero j))")
        else:
            more, count, last, _, used = absorbed(facts, x, 2, 3)
            assert (count, last, used) == (n, 4, len(facts)), n
            script, close = script + more, "ha"
        out += f"""theorem absorb_{n} {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ HalfAbsorbed permute m {n} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}  exact ⟨_, by omega, s, {close}⟩

"""
    return out + f"end {namespace}.Absorb\n"


def eqs(code, labels, namespace):
    """The tables of `eq` by count that are functions (utils.py): `product_first_n`,
    `poly_eq_base_extension_or_one`, `poly_eq_extension_dynamic_ret`."""
    out = header(namespace, "Eq", "`eq` of two points and the product of a row, by count: "
                 "tables of one precompile each", (), ["Guest.Arith"])
    at = dict(map(tuple, labels))

    def one(res):  # no element: the one `main` lays down
        def close(facts, x):
            assert facts == [{"op": "add", "a": {"c": 0}, "c": m_(res), "res": {"c": 32}}]
            return f"  refine ⟨_, by omega, s, ?_⟩\n  rw [← {x[0]}, h32]\n  rfl\n"
        return close

    def some(k, shape, proof, one="extVal_one"):
        def close(facts, x):
            assert [(c["op"], c.get("size")) for c in facts] == shape(k), (k, facts)
            term = [x[i] for i, c in enumerate(facts) if c["op"] == "ext"][0]
            if k == 1:
                term = f"(by rw [extVal_one, extA_ef]; exact {term})" if proof is None else \
                    f"(by rw [{one}]; exact {term})"
            return proof(k, x, term) if proof else \
                f"  exact ⟨_, by omega, s, eqProd_of m (by decide) {term}⟩\n"
        return close

    h32, hones = ("h32", "ef m 32 = 1"), ("hones", "Ones m")
    ks = range(1, 33)
    out += table(
        code, at["@function_product_first_n"], "product",
        "**`product_first_n`**: it returns to its caller, with the product of the row's first "
        "elements. The\ncount is the caller's: one the table has.", {},
        lambda k, c: f"ef m (cell m (fp + 4)) = (efs m (cell m (fp + 2)) {k}).prod",
        lambda k: [hones] if k else [h32],
        {0: one(4), **{k: some(k, lambda k: [("add", None), ("ext", k), ("add", None)], lambda k, x, t: (
            f"  refine ⟨_, by omega, s, ?_⟩\n  rw [{x[2]}, {x[0]}]\n"
            f"  exact prod_of m hones (by decide) (by decide) {t}\n")) for k in ks}})
    out += table(
        code, at["@function_poly_eq_base_extension_or_one"], "eq_base",
        "**`poly_eq_base_extension_or_one`**: it returns to its caller, with `eq` of a point of "
        "base elements\nand one of extension elements. The count is the caller's: one the table "
        "has.", {},
        lambda k, c: f"ef m (cell m (fp + 5)) = eqProd m true (cell m (fp + 2)) (cell m (fp + 3)) {k}",
        lambda k: [] if k else [h32],
        {0: one(5), **{k: some(k, lambda k: [("add", None)] * 3 + [("ext", k), ("add", None)],
                               lambda k, x, t: (
            f"  refine ⟨_, by omega, s, ?_⟩\n  rw [{x[4]}, {x[0]}]\n"
            f"  exact eqProd_of m (by decide) {t}\n"), "extVal_one, extA_base") for k in ks}})
    out += table(
        code, at["@function_poly_eq_extension_dynamic_ret"], "eq_ext",
        "**`poly_eq_extension_dynamic_ret`**: it returns to its caller, with `eq` of two points "
        "of extension\nelements. The count is the caller's: one the table has.", {},
        lambda k, c: f"ef m (fp + 6) = eqProd m false (cell m (fp + 2)) (cell m (fp + 3)) {k}",
        special={k: some(k, lambda k: [("ext", k)], None) for k in ks}, skip=1,
        final=lambda k: (f"ef m (cell m (fp + 5)) = eqProd m false (cell m (fp + 2)) "
                         f"(cell m (fp + 3)) {k}", "by rw [a0]; exact hr"))
    return out + f"end {namespace}.Eq\n"


def log2(code, labels, namespace):
    """`log2_ceil_runtime(n)` (utils.py): the logarithm is a hint, checked to be below 31 and
    then by `_verify_log2_ceil`, the function for its value: `n - 2^(log2 - 1) - 1` is a value
    of `log2 - 1` bits."""
    dec = dict(members(labels, "@function_checked_decompose_bits_small_value_const_n_bits="))
    fam = members(labels, "@function__verify_log2_ceil_log2=")
    out = header(namespace, "Log2", "`log2_ceil_runtime`: a logarithm, a hint that is checked",
                 ["Decompose"])
    for k, pc in fam:
        if k < 2:
            assert code[pc] == PANIC, k
            out += f"""theorem verify_{k} {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    False := by
  have s := sem_of_after' permute program m size_le h 1
  sem_simp at s
  exact absurd (s.1.trans (zero_mul fp)) one_ne_zero

"""
            continue
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        assert facts == [
            {"op": "add", "a": {"c": 2 ** (k - 1)}, "c": m_(3), "res": m_(2)},
            {"op": "add", "a": {"c": 1}, "c": m_(4), "res": m_(3)},
            {"op": "deref", "s0": 5, "s1": 0, "res": facts[2]["res"]},
            {"op": "deref", "s0": 5, "s1": 1, "res": {"fp": 0}},
            {"op": "deref", "s0": 5, "s1": 2, "res": m_(4)},
            {"op": "deref", "s0": 5, "s1": 3, "res": m_(6)}], k
        said = []
        script, x = read(path, {dec[k - 1]: (f"Decompose.decompose_{k - 1} permute m", True)}, said)
        (_, hyp), = said
        out += f"""theorem verify_{k} {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ 2 ^ {k - 1} < (cell m (fp + 2)).val ∧ (cell m (fp + 2)).val ≤ 2 ^ {k} := by
{script}  rw [{x[4]}] at {hyp}
  exact ⟨_, by omega, s, log2_ceil_of {k - 1} {hyp} (length_cells ..) (by decide) {x[0]} {x[1]}⟩

"""
    # the function: the hint is below 31, and the call by its value
    pc = dict(map(tuple, labels))["@function_log2_ceil_runtime"]
    base = code[pc + 5]["a"]["c"]
    assert code[pc:pc + 7] == [
        {"op": "add", "a": {"c": 1}, "c": m_(4), "res": {"c": len(fam)}},
        {"op": "deref", "s0": 3, "s1": 0, "res": m_(5)},
        {"op": "add", "a": m_(3), "c": m_(6), "res": m_(4)},
        {"op": "deref", "s0": 6, "s1": 0, "res": m_(7)},
        {"op": "mul", "a": {"c": 4}, "c": m_(3), "res": m_(9)},
        {"op": "add", "a": {"c": base}, "c": m_(9), "res": m_(10)},
        {"op": "jump", "cond": {"c": 1}, "dest": m_(10), "fp": {"fp": 0}}], pc

    def spec(k, c):
        j = k - 1 if isinstance(k, int) else f"({k} - 1)"
        return f"2 ^ {j} < ({c[2]}).val ∧ ({c[2]}).val ≤ 2 ^ {k}"

    text, join, cells_ = entries(code, "entry", base, 4,
                                 {k: (f"verify_{k} permute m", True) for k, _ in fam if k >= 2},
                                 spec)
    assert code[join] == RETURN and cells_[2] == "cell m (fp + 2)", join
    cases = ""
    for k, callee in fam:
        if k >= 2:
            cases += f"""    · obtain ⟨d', le, s, hr⟩ := entry_{k} permute m s
      exact ⟨d', by omega, s, by decide, hr⟩
"""
            continue
        e = base + 4 * k
        frame = code[e]["s0"]
        assert code[e:e + 4] == [
            {"op": "deref", "s0": frame, "s1": 0, "res": code[e]["res"]},
            {"op": "deref", "s0": frame, "s1": 1, "res": {"fp": 0}},
            {"op": "deref", "s0": frame, "s1": 2, "res": m_(2)},
            {"op": "jump", "cond": {"c": 1}, "dest": {"c": callee}, "fp": m_(frame)}], k
        text += f"""theorem entry_{k} {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨4 * natToF {k} + {base}, fp⟩) : False := by
  rw [show (4 * natToF {k} + {base} : F) = {e} from by decide] at h
  have s := sem_of_after' permute program m size_le h 4
  sem_simp at s
  sem_split s with x
  exact verify_{k} permute m s

"""
        cases += f"    · exact (entry_{k} permute m s).elim\n"
    out += text + f"""/-- **`log2_ceil_runtime`**: it returns to its caller, with the count of bits of what it
was given, less one. -/
theorem log2_ceil (hm : m.size ≤ 2 ^ 26) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Log2Ceil (cell m (fp + 2)) (cell m (fp + 3)) := by
  have s := sem_of_after' permute program m size_le h 7
  sem_simp at s
  sem_split_mem s with a
  have hlt := lt_of_in m hm a1m a3m a2 a0 (by decide)
  obtain ⟨k, hk, hk'⟩ : ∃ k, k < {len(fam)} ∧ cell m (fp + 3) = natToF k :=
    ⟨_, hlt, (natToF_val_self _).symm⟩
  rw [a5, a4, hk'] at s
  obtain ⟨d', le, s, h2, hr⟩ : ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{join}, fp⟩
      ∧ 2 ≤ k ∧ {spec("k", cells_)} := by
    interval_cases k
{cases}  replace s := sem_of_after' permute program m size_le s 1
  sem_simp at s
  sem_split s with r
  exact ⟨_, by omega, s, k, hk', h2, hk, hr⟩

"""
    return out + f"end {namespace}.Log2\n"


def commit(code: list[dict], labels: list[list], namespace: str) -> str:
    """`parse_whir_commitment_const(fs, num_ood)` (whir.py): a root read, points sampled out
    of the domain, and the answers at them read."""
    receive_ = dict(members(labels, "@function_fs_receive_chunks_n_chunks="))
    sample_ = dict(members(labels, "@function_fs_sample_chunks_n_chunks="))
    out = header(namespace, "Commit", "`parse_whir_commitment_const`: a commitment read, a "
                 "function by count of points out of the domain", ["Receive", "Sample"])
    for k, pc in members(labels, "@function_parse_whir_commitment_const_num_ood="):
        chunks = (5 * k + 7) // 8
        one = "h32 " if chunks >= 2 else ""
        callees = {receive_[1]: ("Receive.receipt_1 permute m", False),
                   receive_[chunks]: (f"Receive.receipt_{chunks} permute m", False),
                   sample_[chunks]: (f"Sample.sample_{chunks} permute m {one}".strip(), False)}
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        said = []
        script, x = read(path, callees, said)
        assert [path[t][1]["to"] for t, _ in said] == [receive_[1], sample_[chunks], receive_[chunks]]
        # the calls' frames: what each is given and gives, in the caller's cells
        frames = [path[t][1]["frame"] for t, _ in said]
        cell = {(c["s0"], c["s1"]): (operand([], c["res"]), x[j]) for j, c in enumerate(facts)
                if c["op"] == "deref" and c["s0"] in frames and c["s1"] >= 2}
        a, b, c = frames
        assert [cell[f, 2][0] for f in frames] == ["cell m (fp + 2)", cell[a, 3][0], cell[b, 3][0]]
        assert [cell[c, 3][0], cell[a, 4][0], cell[b, 4][0], cell[c, 4][0]] == [
            f"cell m (fp + {i})" for i in (3, 4, 5, 6)], (k, pc)
        pad = [j for j, f in enumerate(facts) if f["op"] == "deref" and f["s0"] == 6]
        assert [facts[j] for j in pad] == [{"op": "deref", "s0": 6, "s1": off, "res": {"c": 0}}
                                           for off in range(5 * k, 8 * chunks)], (k, pc)
        for f, (_, hyp) in zip(frames, said):
            script += f"  rw [{cell[f, 2][1]}, {cell[f, 3][1]}, {cell[f, 4][1]}] at {hyp}\n"
        zeros = ", ".join(x[j] for j in pad)
        out += f"""theorem commit_{k} {'(h32 : ef m 32 = 1) ' if one else ''}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ CommitmentRead permute m {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))
        (cell m (fp + 5)) (cell m (fp + 6)) := by
{script}  exact ⟨_, by omega, s, ⟨_, _, {said[0][1]}.1, {said[1][1]}, {said[2][1]}.1,
    fun i h1 h2 => by interval_cases i; exacts [{zeros}]⟩, {said[0][1]}.2, {said[2][1]}.2⟩

"""
    one = lambda k: [("h32", "ef m 32 = 1")] if (5 * k + 7) // 8 >= 2 else []
    out += table(
        code, dict(map(tuple, labels))["@function_parse_commitment"], "parse",
        "**`parse_commitment`**: it returns to its caller, a commitment read. The count of "
        "points out of\nthe domain is the caller's: one the table has.",
        {k: (f"commit_{k} permute m{''.join(' ' + n for n, _ in one(k))}", True)
         for k, _ in members(labels, "@function_parse_whir_commitment_const_num_ood=")},
        lambda k, c: f"CommitmentRead permute m {k} ({c[2]}) ({c[3]}) ({c[4]}) ({c[5]}) ({c[6]})", one)
    return out + f"end {namespace}.Commit\n"


def tree(path, callees, leaf, index=None, mem=False, hyp="h", tag="c", known=(), join=None,
         joined=0):
    """The Lean that reads a run with its branches, and at each end what `leaf` gives: of how
    it ends, what is known on the way (`read`'s items, each branch's side among them), and
    the way: `z` or `o` by branch. `joined` joins are before it."""
    items = []
    script, _ = read(path, callees, hyp=hyp, tag=tag, items=items, mem=mem,
                     index=lambda t, items: index(t, list(known) + items),
                     join=lambda way, items, side, nth: join(way, list(known) + items, side, nth),
                     joined=joined)
    known = list(known) + items
    kind, last = path[-1]
    if kind == "panic":  # the fact before it is false
        return script + f"  exact absurd ({known[-1][1]}.trans (zero_mul fp)) one_ne_zero\n"
    if kind != "branch":
        return script + leaf(kind, last, known, tag[1:])
    joined += sum(kind == "join" for kind, _ in path)
    script += f"  rcases s with ⟨{tag}z, s⟩ | ⟨{tag}o, s⟩\n"
    for side in ("zero", "one"):
        sub = tree(last[side], callees, leaf, index, mem, "s", tag + side[0],
                   known + [(None, tag + side[0])], join, joined)
        script += "  · " + indent(sub, 2)[4:]
    return script


def calls(path):
    """Where a run with its branches calls, in order."""
    out = [c["to"] for kind, c in path if kind == "call"]
    if path and path[-1][0] == "branch":
        out += calls(path[-1][1]["zero"]) + calls(path[-1][1]["one"])
    return out


def texts(path):
    """The theorems of the entries of the tables a run goes through."""
    out = "".join(t["text"] for kind, t in path if kind == "table")
    if not path:
        return out
    if path[-1][0] == "branch":
        out += texts(path[-1][1]["zero"]) + texts(path[-1][1]["one"])
    return out


def by_hand(lemma, on, hyps, joins=0):
    """What the lemmas written by hand show on the way: that a table's index is one it has
    (`{lemma}.index`, or what the table's own `index` gives of it and what is known), and
    what holds where two sides meet (`{lemma}.Met`, by `{lemma}.met_z` and `met_o`, or by the
    ways there if the sides branch, of the last `joins` things known before the sides, and
    what is known on each; `Met1` and `met1_..` at the run's next such place, and so on)."""
    def index(t, items):
        if callable(t.get("index")):
            return t["index"](t, items)
        return f"{lemma}.{t.get('index', 'index')}{on}\n      " \
            + lines([n for n, _ in hyps] + [n for _, n in items], 6, sep="")

    def join(way, items, side, nth):
        nth = nth or ""
        if not way:
            return f"{lemma}.Met{nth}{on} fp"
        return f"{lemma}.met{nth}_{way}{on}\n      " \
            + lines([n for n, _ in hyps] + [n for _, n in items[-joins:] + side], 6, sep="")
    return index, join


def two_exp(code, base, stride, arg, name="two_exp"):
    """`two_exp`, inline: a table of the powers of two."""
    cell = code[base]["c"]["m"]
    assert all(code[base + stride * k] == {"op": "add", "a": {"c": 0}, "c": m_(cell),
                                           "res": {"c": 2 ** k % 2130706433}} for k in range(33))
    return dict(name=name, callees={},
                spec=lambda k, c: f"cell m (fp + {cell}) = natToF (2 ^ {k})",
                special={k: lambda facts, x: f"  exact ⟨_, by omega, s, {x[0]}.symm⟩\n"
                         for k in range(33)})


def fn(code, pc, name, lemma, callees, hyps=(), on=" m", tables=(), mem=False,
       bundle=lambda kind, known, way: ("", known), joins=0, rec=False, plain=False):
    """A function read to its ends, each closed by a lemma that is written by hand:
    `{lemma}.of` (`_` and the way, if it branches) from the facts, to `{lemma}.Spec`. Both are
    `on` the memory, or the permutation and the memory. With `joins`, sides that meet are not
    gone through one by one (`by_hand`). With `rec`, the function calls itself, not to return
    where it would: it has `inv : {lemma}.Inv` of its frame, its lemmas are given that after
    the hypotheses, and the call is read by `ih`, of a frame with `inv` later in the run.
    `plain`: that it returns, and no more (no lemma)."""
    hyps = list(hyps)
    kept = [("inv", f"{lemma}.Inv{on} fp")] if rec else []
    start = (f"  refine rec_of permute m program ({lemma}.Inv{on}) ({lemma}.Spec{on})\n"
             "    (fun {d fp} ih inv h => ?_) inv h\n") if rec else ""
    def leaf(kind, last, known, way):
        assert kind == "ret", (name, kind)
        more, known = bundle(kind, known, way)
        if plain:
            return more + "  exact ⟨_, by omega, s, trivial⟩\n"
        args = lines([n for n, _ in hyps + kept] + [n for _, n in known], 4, sep="")
        return more + PROBE + f"  exact ⟨_, by omega, s, {lemma}.of{'_' + way if way else ''}{on}\n    {args}⟩\n"
    index, join = by_hand(lemma, on, hyps + kept, joins)
    path = run(code, pc, tables=tables, joins=bool(joins), panics=True)
    proof = tree(path, callees, leaf, index, mem, join=join)
    binders = "".join(f"({n} : {t}) " for n, t in hyps + kept)
    return texts(path) + f"""theorem {name} {{n d : ℕ}} {{fp : F}} {binders}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ {"True" if plain else f"{lemma}.Spec{on} fp"} := by
{start}{proof}
"""


def seg(code, start, stop, name, lemma, callees, hyps=(), on=" permute m", tables=(),
        bundle=lambda kind, known, way: ("", known), used=None, plain=False):
    """A part of a function, from `start` until the run is at `stop`, in its frame: what is
    known there, as it is, is `{lemma}.Post` (which `lemma_skel.py --post` writes, from the
    run). Of `hyps` the theorem has those its proof names: `used` is given their names."""
    def leaf(kind, last, known, way):
        more, known = bundle(kind, known, way)
        if plain:  # (that the run is there, and no more)
            return more + "  exact ⟨_, by omega, s, trivial⟩\n"
        if PROBE:  # (for `lemma_skel.py`: what is known, by name)
            args = lines([n for n, _ in hyps] + [n for _, n in known], 4, sep="")
            return more + PROBE + f"  exact ⟨_, by omega, s, {lemma}.of{on}\n    {args}⟩\n"
        args = lines([n for _, n in known], 4, sep=",")
        return more + f"  exact ⟨_, by omega, s,\n    {args}⟩\n"
    path = run(code, start, until=stop, tables=tables)  # (no `stop`: to the function's return)
    there = f"⟨{stop}, fp⟩" if stop is not None else "⟨cell m fp, cell m (fp + 1)⟩"
    proof = tree(path, callees, leaf, by_hand(lemma, on, list(hyps))[0])
    hyps = [(n, t) for n, t in hyps if re.search(rf"\b{n}\b", proof)]
    if used is not None:
        used.append([n for n, _ in hyps])
    binders = "".join(f"({n} : {t}) " for n, t in hyps)
    return texts(path) + f"""theorem {name} {{n d : ℕ}} {{fp : F}} {binders}
    (h : After permute program m n d ⟨{start}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' {there}
      ∧ {"True" if plain else f"{lemma}.Post{on} fp"} := by
{proof}
"""


def loop(code, pc, name, lemma, callees, hyps=(), on=" m", mem=False,
         bundle=lambda kind, known, way: ("", known), tables=(), joins=0, inv=False,
         plain=False):
    """A loop: a function that returns or calls itself to return where it would. Each end of a
    turn is closed by a lemma written by hand, `{lemma}.exit_..` or `{lemma}.body_..` by the
    way, to `{lemma}.Exit` and `{lemma}.Body`; and the turns together by `{lemma}.spec`, to
    `{lemma}.Spec`. `bundle` is a proof that goes before an end's lemma: of how the run ends,
    what is known and the way, the Lean and what is then known. `FRAME` in `on` is where the
    frame has the next turn's. With `joins`, sides that meet are not gone through one by one
    (`by_hand`). With `inv`, a turn has `inv : {lemma}.Inv` of its frame, which its lemmas are
    given after the hypotheses, and `body_..` shows of the next turn's too: `Body ∧ Inv`
    (with `inv=2`, `spec` is given the hypotheses and the first turn's too). `plain`: that it
    returns, and no more (no lemmas)."""
    frames = set()
    hyps = list(hyps)
    kept = [("inv", f"{lemma}.Inv{on} fp")] if inv else []
    index, join = by_hand(lemma, on, hyps + kept, joins)

    def leaf(kind, last, known, way):
        more, known = bundle(kind, known, way)
        if kind == "ret" and plain:
            return more + "  exact Or.inl ⟨_, by omega, s, trivial⟩\n"
        if kind == "ret":
            args = lines([n for n, _ in hyps + kept] + [n for _, n in known], 6, sep="")
            return more + PROBE + f"  exact Or.inl ⟨_, by omega, s, {lemma}.exit_{way}{on}\n      {args}⟩\n"
        assert kind == "tail" and last["to"] == pc, (name, kind)
        k = last["frame"]
        frames.add(k)
        ret = [next(n for c, n in known if c and c["op"] == "deref"
                    and (c["s0"], c["s1"], c["res"]) == (k, i, m_(i))) for i in (0, 1)]
        if plain:
            return more + f"  exact Or.inr ⟨_, by omega, s, trivial, {ret[0]}, {ret[1]}⟩\n"
        args = lines([n for n, _ in hyps + kept] + [
            n for _, n in known if n not in ret + [r + "m" for r in ret]], 6, sep="")
        if inv:
            return more + PROBE + (
                f"  obtain ⟨body, next⟩ := {lemma}.body_{way}{on}\n      {args}\n"
                f"  exact Or.inr ⟨_, by omega, s, body, next, {ret[0]}, {ret[1]}⟩\n")
        return more + PROBE + (f"  exact Or.inr ⟨_, by omega, s, {lemma}.body_{way}{on}\n      {args},\n"
                        f"    {ret[0]}, {ret[1]}⟩\n")
    path = run(code, pc, tables=tables, joins=bool(joins))
    script = tree(path, callees, leaf, index, mem, join=join)
    k, = frames
    binders = "".join(f"({n} : {t}) " for n, t in hyps)
    names = "".join(f" {n}" for n, _ in hyps)
    keeps = "".join(f"({n} : {t}) " for n, t in kept)
    said = lambda what: "(fun _ : F => True)" if plain else f"{lemma}.{what}{on}"
    return (texts(path) + f"""theorem {name}_step {binders}{{n d : ℕ}} {{fp : F}} {keeps}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    (∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧\n      {said('Exit')} fp)
    ∨ (∃ d', d < d' ∧ After permute program m n d' ⟨{pc}, cell m (fp + {k})⟩\n        ∧ {said('Body')} fp{f"""
        ∧ {lemma}.Inv{on} (cell m (fp + {k}))""" if inv else ""}
        ∧ cell m (cell m (fp + {k})) = cell m fp
        ∧ cell m (cell m (fp + {k}) + 1) = cell m (fp + 1)) := by
{script}
theorem {name} {binders}{{n d : ℕ}} {{fp : F}} {keeps}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ {'True' if plain else f'{lemma}.Spec{on} fp'} := by
  obtain ⟨d', le, s, hs⟩ := {f"""loop_of_inv permute program m (fun fp => cell m (fp + {k}))
    ({lemma}.Inv{on})""" if inv else f"""loop_of permute program m (fun fp => cell m (fp + {k}))"""}
    ({said('Exit')}) ({said('Body')})\n    ({name}_step permute m{names}){" inv" if inv else ""} h
  exact ⟨d', le, s, {"trivial" if plain else f"""{lemma}.spec{on} {"".join(n + " " for n, _ in hyps) + "inv " if inv == 2 else ""}hs"""}⟩

""").replace("FRAME", str(k))


def loops(labels):
    """The loops' functions by where they are written: (file, line, which of those there)."""
    out, seen = {}, {}
    for n, pc in labels:
        if n.startswith("@function_@loop_"):
            i, file, line = map(int, re.findall(r"\d+", n))
            seen.setdefault((file, line), []).append((i, pc))
    for key, at in seen.items():
        for k, (_, pc) in enumerate(sorted(at)):
            out[key + (k,)] = pc
    return out


def hashing(code, labels, namespace):
    """The hashes of slices whose length is the caller's (hashing.py)."""
    out = header(namespace, "Hashing", "`slice_hash_range` and `slice_hash_runtime`: the hash "
                 "of a slice whose count of chunks is the caller's", ["Absorb"], ["Guest.Hashing"])
    at = dict(map(tuple, labels))
    turn = loops(labels)[6, 67, 0]
    out += loop(code, turn, "slice_hash_range_loop", "SliceHashRange.Loop", {}, on=" permute m")
    out += fn(code, at["@function_slice_hash_range"], "slice_hash_range",
              "SliceHashRange", {turn: ("slice_hash_range_loop permute m", True)},
              [("hm", "m.size ≤ 2 ^ 26"), ("h32", "ef m 32 = 1")], on=" permute m")

    def batch(kind, known, way):  # a turn's chunks, absorbed
        if kind != "tail":
            return "", known
        p = next(i for i, (c, _) in enumerate(known) if c and c["op"] == "poseidon") - 1
        script, n, _, dlast, used = absorbed([c for c, _ in known[p:]], [n for _, n in known[p:]],
                                             known[p + 1][0]["a"]["m"], known[p + 1][0]["b"]["m"])
        assert n == 64, n
        return script, known[:p] + [(None, "ha"), (None, f"e{dlast}")] + known[p + used:]
    turn = loops(labels)[6, 138, 0]
    out += loop(code, turn, "slice_hash_runtime_loop", "SliceHashRuntime.Loop", {},
                on=" permute m", mem=True, bundle=batch)
    out += fn(code, at["@function_slice_hash_runtime"], "slice_hash_runtime", "SliceHashRuntime",
              {turn: ("slice_hash_runtime_loop permute m", True)}, [("hm", "m.size ≤ 2 ^ 26")],
              on=" permute m", mem=True, tables=[dict(
                  name="slice_hash_runtime_rest",
                  callees={r: (f"Absorb.absorb_{r} permute m", True) for r in range(64)},
                  spec=lambda k, c: f"HalfAbsorbed permute m {k} ({c[2]}) ({c[3]}) ({c[4]})")])
    return out + f"end {namespace}.Hashing\n"


def checks(known):
    """The guest's checks that a cell's value is below a bound (`lt_of_in`: it and what it lacks
    of the bound less one are both addresses), among what is known: by cell, the proof and the
    bound, and the names of the facts each is of."""
    facts = [(c, n) for c, n in known if c]
    bound = {c["c"]["m"]: (c["res"]["c"], n) for c, n in facts if c["op"] == "add"
             and c["a"] == {"c": 1} and "m" in c["c"] and "c" in c["res"]}
    out = {}
    for c, n in facts:
        if c["op"] == "add" and "m" in c["a"] and "m" in c["c"] and c["res"].get("m") in bound:
            k, d = bound[c["res"]["m"]]
            a, b = (next(nm for f, nm in facts if f["op"] == "deref" and (f["s0"], f["s1"]) == (x, 0))
                    for x in (c["a"]["m"], c["c"]["m"]))
            out[c["a"]["m"]] = (f"lt_of_in m hm {a}m {b}m {n} {d} (by decide)", k,
                                [a, a + "m", b, b + "m", n, d])
    return out


def checked(t, items):
    """A table's index is one it has, when the guest checks it to be (`checks`)."""
    proof, k, _ = checks(items)[t["arg"]]
    assert k == len(t["ks"]), t["name"]
    return (f"(⟨_, {proof}, (natToF_val_self _).symm⟩ :\n"
            f"      ∃ k, k < {k} ∧ cell m (fp + {t['arg']}) = natToF k)")


def merkle(code, labels, namespace):
    """The Merkle openings of a round's queries (whir.py, with utils.py's query inlined)."""
    out = header(namespace, "Merkle", "`decompose_and_verify_merkle_batch_const`: a round's "
                 "queries opened, by height and count of a leaf's chunks", [], ["Guest.Merkle"])
    prefix = "@function_decompose_and_verify_merkle_batch_const_height="
    address = "by simp only [{}add_assoc]; rfl"
    batches = {}  # by address: the height, the count of chunks, the generator
    heights = []
    for label, pc in labels:
        if not label.startswith(prefix):
            continue
        h, n = map(int, re.findall(r"\d+", label[len(prefix):]))
        name = f"batch_{h}_{n}"
        turn = next(c["dest"]["c"] for c in code[pc:] if c["op"] == "jump")
        steps = []  # the tables: a nibble's sixteen values, each some levels and a power

        def step(code, base, stride, arg, name=name, steps=steps):
            levels = [c for c in code[base:base + stride] if c["op"] == "poseidon"]
            t = dict(L=len(levels), arg=arg, stride=stride, pw=code[base + len(levels)]["c"]["m"],
                     w=code[base + stride + len(levels)]["res"]["c"], sin=levels[0]["a"],
                     path=levels[0]["b"], sout=levels[-1]["res"])
            steps.append(t)

            def close(facts, x, t=t):
                at, chain = t["sin"], ""
                for f, nm in zip(facts[:t["L"]], x):
                    side = "z" if f["a"] == at else "o"
                    assert f["b" if side == "o" else "a"] == at
                    level = f"Climbed.{side} permute m {nm}"
                    chain = f"({chain}).append permute m\n    ({level}) ({address.format('')})" \
                        if chain else level
                    at = f["res"]
                return (f"  exact ⟨_, by omega, s, ⟨{chain},\n"
                        f"    by rw [← {x[t['L']]}]; decide⟩⟩\n")
            return dict(
                name=f"{name}_nibble{len(steps) - 1}", callees={}, index=checked,
                special={v: close for v in range(16)},
                spec=lambda i, c, t=t: (
                    f"Step permute m ({t['w']} : F) {t['L']} ({i} % 2 ^ {t['L']})\n        "
                    f"({operand([], t['sin'])}) ({operand([], t['path'])}) "
                    f"({operand([], t['sout'])}) (cell m (fp + {t['pw']}))"))

        def opened(kind, known, way, n=n, h=h, steps=steps):
            if kind != "tail":
                return "", known
            script, gone = "", set()
            # what the guest checks to be below a bound
            below = checks(known)
            for x, (proof, k, of) in below.items():
                script += f"  have r{x} : (cell m (fp + {x})).val < {k} := {proof}\n"
                gone |= set(of)
            # the leaf: its chunks from the last
            pos = [(c, nm) for c, nm in known if c and c["op"] == "poseidon"]
            adds = {c["res"]["m"]: (c, nm) for c, nm in known if c and c["op"] == "add"
                    and "m" in c["res"] and "c" in c["a"]}
            iv, data, last = operand([], pos[0][0]["a"]), pos[-1][0]["b"]["fp"], pos[-1][0]["res"]["fp"]
            assert len(pos) == n
            script += f"  have l0 := RtlAbsorbed.zero permute m {n} ({iv}) (fp + {data})\n"
            for k, (c, nm) in enumerate(pos[:-1]):
                rules, o = "", c["b"]
                while "m" in o:
                    f, rule = adds[o["m"]]
                    rules, o = rules + rule + ", ", f["c"]
                    if "m" in f["c"]:
                        gone.add(rule)  # (how far the chunk is, is the member's own)
                script += (f"  have l{k + 1} := l{k}.snoc permute m {nm}\n"
                           f"    ({address.format(rules)})\n")
                gone.add(nm)
            gone.add(pos[-1][1])
            script += (f"  have leaf : Leaf permute m {n} (cells m ({iv}) 8) (fp + {data}) "
                       f"(fp + {last + 8}) :=\n    l{n - 1}.leaf permute m {pos[-1][1]} rfl rfl "
                       f"(by rw [add_assoc]; rfl)\n")
            # the path: a nibble's levels after another's, and the product of their powers
            groups = [i for i, (c, nm) in enumerate(known)
                      if c is None and re.fullmatch(r"c\w*\di", nm)]
            assert len(groups) == len(steps) and sum(t["L"] for t in steps) == h
            index, w0, done = [], steps[0]["w"], ""
            for k, (g, t) in enumerate(zip(groups, steps)):
                i, lt, a, said = [nm for _, nm in known[g:g + 4]]
                mul, prod = next((c, nm) for c, nm in known if c and c["op"] == "mul"
                                 and c["c"] == {"m": t["pw"]})
                gone |= {i, lt, a, said, prod}
                gone.add([nm for c, nm in known if c and c["op"] == "mul"  # (the table's stride)
                          and (c["a"], c["c"]) == ({"c": t["stride"]}, {"m": t["arg"]})][-1])
                script += (f"  rw [show {i} = (cell m (fp + {t['arg']})).val from\n"
                           f"    natToF_inj (lt_trans {lt} (by decide)) (Fin.isLt _)\n"
                           f"      ({a}.symm.trans (natToF_val_self _).symm)] at {said}\n")
                value = f"(cell m (fp + {t['arg']})).val % {2 ** t['L']}"
                if k == 0:
                    one = next(nm for c, nm in known if c and c["op"] == "add"
                               and (c["a"], c["c"], c["res"]) == ({"c": 0}, mul["a"], {"c": 1}))
                    gone.add(one)
                    script += f"  have a0 := {said}.first permute m {one} {prod}\n"
                    index.append(value)
                else:
                    before = steps[k - 1]
                    step = f"({t['w']} : F) = ({before['w']} : F) ^ 2 ^ {before['L']}"
                    script += f"  have g{k} : ({t['w']} : F) = ({w0} : F) ^ 2 ^ ({done}) := by\n" + (
                        "    decide\n" if k == 1 else
                        f"    rw [show {step} from by decide, g{k - 1}, ← pow_mul, ← pow_add]\n")
                    script += (f"  have a{k} := a{k - 1}.append permute m {said}\n"
                               f"    ({address.format('')}) g{k} {prod}\n")
                    index.append(f"{2 ** sum(u['L'] for u in steps[:k])} * ({value})")
                done += (" + " if done else "") + str(t["L"])
            first, end = steps[0], steps[-1]
            script += (f"  have path : Step permute m ({w0} : F) {h}\n      ({' + '.join(index)})\n"
                       f"      ({operand([], first['sin'])}) ({operand([], first['path'])}) "
                       f"({operand([], end['sout'])})\n      (cell m (fp + {mul['res']['m']})) "
                       f":= a{len(steps) - 1}\n")
            return script, [it for it in known if it[1] not in gone] + [
                (None, f"r{x}") for x in below] + [
                (None, nm) for nm in ("leaf", "path", "(by simp only [siblingStart, add_assoc]; rfl)",
                                      "(by omega)", "(by decide)")]
        hm = [("hm", "m.size ≤ 2 ^ 26")]
        out += loop(code, turn, name + "_loop", "MerkleQuery", {}, hm,
                    f" permute m {h} {n} (GENERATOR : F) FRAME", True, opened, [step] * 6,
                    4).replace("GENERATOR", str(steps[0]["w"]))
        out += fn(code, pc, name, "MerkleBatch", {turn: (f"{name}_loop permute m hm", True)}, hm,
                  f" permute m {h} {n} ({steps[0]['w']} : F)", mem=True)
        batches[pc] = (h, n, steps[0]["w"])
    for h, pc in members(labels, "@function_decompose_and_verify_merkle_batch_with_height_height="):
        # one of two counts of chunks, or it fails
        to = calls(run(code, pc, panics=True))
        (_, a, w), (_, b, _) = (batches[t] for t in to)
        out += fn(code, pc, f"height_{h}", "MerkleHeight",
                  {t: (f"batch_{h}_{batches[t][1]} permute m hm", True) for t in to}, hm,
                  f" permute m {h} {a} {b} ({w} : F)", mem=True)
        heights.append(f"({h}, {a}, {b}, ({w} : F))")
    out += f"""/-- The heights a round's queries are opened at, each with its two counts of a leaf's chunks
and its generator. -/
def heights : List (ℕ × ℕ × ℕ × F) := [{lines(heights, 2)}]

"""
    return out + f"end {namespace}.Merkle\n"


def dots(code, labels, namespace):
    """`dot_product_ee_dynamic` (utils.py): a dot product of two rows of extension elements,
    the count the caller's: 512, or one a table of one precompile each has."""
    out = header(namespace, "Dot", "`dot_product_ee_dynamic`: a dot product whose count is the "
                 "caller's", (), ["Guest.Dot"])
    at = dict(map(tuple, labels))

    def close(facts, x):
        (c,) = facts
        assert (c["op"], c["kind"]) == ("ext", "dot")
        one = "extA_base" if c["be"] else "extA_ef"
        term = x[0] if c["size"] > 1 else f"(by rw [extVal_one, {one}]; exact {x[0]})"
        return f"  exact ⟨_, by omega, s, dotSum_of m (by decide) {term}⟩\n"
    dot = at["@function_dot_product_ee_dynamic"]
    out += fn(code, dot, "dot_ee", "DotEE", {}, [(
        "hn", "cell m (fp + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 5) = natToF k")],
        tables=[dict(name="dot_ee_of", callees={}, special={k: close for k in range(1, 400)},
                     spec=lambda k, c: (f"ef m (cell m (fp + 4)) = dotSum m false "
                                        f"(cell m (fp + 2)) (cell m (fp + 3)) {k}"))])
    # the folds of a round's leaves (whir.py, `sample_stir_indexes_and_fold`): a dot product a
    # query, of extension elements by the function, of base elements by its table read inline
    turns = loops(labels)
    out += loop(code, turns[3, 390, 0], "fold_ee", "Fold",
                {dot: ("dot_ee permute m (by rw [⟪5⟫]; exact inv)", True)}, on=" m false FRAME",
                mem=True, inv=True)
    out += loop(code, turns[3, 387, 0], "fold_be", "Fold", {}, on=" m true FRAME", mem=True,
                inv=True, tables=[dict(
        name="fold_be_of", callees={}, special={k: close for k in range(1, 400)},
        spec=lambda k, c: (f"ef m (cell m (fp + 14)) = dotSum m true "
                           f"(cell m (fp + 12)) (cell m (fp + 6)) {k}"))])
    return out + f"end {namespace}.Dot\n"


def stir(code, labels, namespace):
    """`sample_stir_indexes_and_fold` (whir.py, with fiat_shamir.py's `fs_sample_queries`
    inlined): a round's queries sampled, opened and folded."""
    out = header(namespace, "Stir", "`sample_stir_indexes_and_fold`: a round's queries sampled, "
                 "opened and folded", ["Grinding", "Decompose", "Sample", "Merkle", "EqMle", "Dot"],
                 ["Guest.Stir"])
    at, turns = dict(map(tuple, labels)), loops(labels)
    hm, h32 = ("hm", "m.size ≤ 2 ^ 26"), ("h32", "ef m 32 = 1")
    count = "cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k"
    hyps = [hm, h32, ("b", "ℕ"), ("hb", "b < 31"), ("hbits", "cell m (fp + 10) = natToF b"),
            ("kf", "ℕ"), ("hkf", "kf < 10"), ("hf", "cell m (fp + 5) = natToF kf"), ("hn", count)]
    callees = {
        at["@function_fs_grinding"]: (
            "(fun s => Grinding.grinding permute m hm b hb s (by rw [⟪3⟫]; exact hbits))", True),
        dict(members(labels, "@function_checked_decompose_bits_small_value_const_n_bits="))[9]: (
            "Decompose.decompose_9 permute m", True),
        at["@function_compute_eq_mle_extension_dynamic"]: (
            "(fun s => EqMle.eq_mle permute m h32 kf hkf s (by rw [⟪3⟫]; exact hf))", True),
        turns[3, 390, 0]: ("Dot.fold_ee permute m (by rw [Fold.Inv, ⟪7⟫]; exact hn)", True),
        turns[3, 387, 0]: ("Dot.fold_be permute m (by rw [Fold.Inv, ⟪7⟫]; exact hn)", True)}
    for h, pc in members(labels, "@function_decompose_and_verify_merkle_batch_with_height_height="):
        callees[pc] = (f"Merkle.height_{h} permute m hm", True)
    sampled = dict(
        name="stir_sample", spec=lambda k, c: f"Sampled permute m {k} ({c[2]}) ({c[3]}) ({c[4]})",
        hyps=lambda k: [h32] if k >= 2 else [],
        callees={k: (f"Sample.sample_{k} permute m{' h32' if k >= 2 else ''}", False)
                 for k, pc in members(labels, "@function_fs_sample_chunks_n_chunks=")})
    out += fn(code, at["@function_sample_stir_indexes_and_fold"], "stir", "Stir", callees, hyps,
              " permute m Merkle.heights", [sampled], True, joins=4)
    return out + f"end {namespace}.Stir\n"


def sumloop(code, labels, namespace):
    """The sumchecks whose count of rounds is the caller's (whir.py): `sumcheck_verify` with its
    helper, and `sumcheck_verify_with_grinding`, each a loop of rounds."""
    out = header(namespace, "Sumloop", "`sumcheck_verify` and `sumcheck_verify_with_grinding`: "
                 "the rounds of a sumcheck, a loop", ["Receive", "Grinding"], ["Guest.Sumloop"])
    at, turns = dict(map(tuple, labels)), loops(labels)
    receive = {dict(members(labels, "@function_fs_receive_chunks_n_chunks="))[2]: (
        "Receive.receive_2 permute m", False)}
    hyps = [("hones", "Ones m"), ("h32", "ef m 32 = 1")]
    ground = [("hm", "m.size ≤ 2 ^ 26")] + hyps + [("b", "ℕ"), ("hb", "b < 31")]
    grinding = {at["@function_fs_grinding"]: (
        "(fun s => Grinding.grinding permute m hm b hb s (by rw [⟪3⟫]; exact inv))", True)}
    turn = turns[3, 275, 0]
    out += loop(code, turn, "ground_loop", "GroundRounds", {**receive, **grinding}, ground,
                " permute m b FRAME", True, inv=True)
    out += fn(code, at["@function_sumcheck_verify_with_grinding_degree=2"], "ground",
              "GroundSumcheck", {turn: (
                  "ground_loop permute m hm hones h32 b hb (by rw [GroundRounds.Inv, ⟪5⟫]; "
                  "exact hbits)", True)},
              ground + [("hbits", "cell m (fp + 5) = natToF b")], " permute m b", mem=True)
    turn, helper = turns[3, 224, 0], at["@function_sumcheck_verify_helper_degree=2"]
    out += loop(code, turn, "rounds_loop", "PlainRounds", receive, hyps, " permute m FRAME", True)
    out += fn(code, helper, "helper", "PlainHelper",
              {turn: ("rounds_loop permute m hones h32", True)}, hyps, " permute m", mem=True)
    out += fn(code, at["@function_sumcheck_verify_degree=2"], "sumcheck", "PlainSumcheck",
              {helper: ("helper permute m hones h32", True)}, hyps, " permute m", mem=True)
    return out + f"end {namespace}.Sumloop\n"


def receive_ef(code, labels, namespace):
    """`fs_receive_ef(fs, n)` (fiat_shamir.py): extension elements read from the transcript,
    what pads their last chunk being zero; and `fs_receive_ef_by_log_dynamic`, a table by the
    logarithm of their count."""
    receive_ = dict(members(labels, "@function_fs_receive_chunks_n_chunks="))
    out = header(namespace, "ReceiveEf", "`fs_receive_ef`: extension elements read from the "
                 "transcript, a function by count", ["Receive"])
    fam = dict(members(labels, "@function_fs_receive_ef_n="))
    for k, pc in sorted(fam.items()):
        chunks = (5 * k + 7) // 8
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        said = []
        script, x = read(path, {receive_[chunks]: (f"Receive.receive_{chunks} permute m", False)}, said)
        (t, hyp), = said
        f = path[t][1]["frame"]
        wrote = {c["s1"]: (c["res"], x[j]) for j, c in enumerate(facts)
                 if c["op"] == "deref" and c["s0"] == f}
        assert [wrote[i][0] for i in (2, 3, 4)] == [m_(2), m_(3), m_(4)], (k, pc)
        pad = [j for j, c in enumerate(facts) if c["op"] == "deref" and c["s0"] == 4]
        assert [facts[j] for j in pad] == [{"op": "deref", "s0": 4, "s1": off, "res": {"c": 0}}
                                           for off in range(5 * k, 8 * chunks)], (k, pc)
        zeros = (f"by interval_cases i; exacts [{', '.join(x[j] for j in pad)}]" if pad
                 else "by omega")
        out += f"""theorem receive_ef_{k} {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Received permute m {chunks} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))
      ∧ ∀ i, {5 * k} ≤ i → i < {8 * chunks} → cell m (cell m (fp + 4) + natToF i) = 0 := by
{script}  rw [{wrote[2][1]}, {wrote[3][1]}, {wrote[4][1]}] at {hyp}
  exact ⟨_, by omega, s, {hyp}, fun i h1 h2 => {zeros}⟩

"""
    for name, pc in labels:
        if name.startswith("@function_fs_receive_ef_by_log_dynamic_"):
            lo, hi = map(int, re.findall(r"\d+", name))
            assert all(2 ** k in fam for k in range(lo, hi)), name
            out += table(
                code, pc, f"receive_ef_log_{lo}_{hi}", "`fs_receive_ef_by_log_dynamic`: a table by "
                "the logarithm of the count.",
                {k: (f"receive_ef_{2 ** k} permute m", True) for k in range(lo, hi)},
                lambda k, c: (f"Received permute m ((5 * 2 ^ {k} + 7) / 8) ({c[2]}) ({c[3]}) ({c[4]})"
                              f"\n      ∧ ∀ i, 5 * 2 ^ {k} ≤ i → i < 8 * ((5 * 2 ^ {k} + 7) / 8) → "
                              f"cell m ({c[4]} + natToF i) = 0"))
    return out + f"end {namespace}.ReceiveEf\n"


def final(code, labels, namespace):
    """`univariate_eval_on_base(coeffs, alpha, n)` and `eval_multilinear_coeffs_rev(coeffs,
    point, n)` (utils.py): the final polynomial's values, each a dot product with a row the
    function lays."""
    out = header(namespace, "Final", "`univariate_eval_on_base` and "
                 "`eval_multilinear_coeffs_rev`: the final polynomial's values", (),
                 ["Guest.Final"])
    for n, pc in members(labels, "@function_univariate_eval_on_base_n="):
        path = run(code, pc)
        script, x = read(path)
        assert len(x) == 2 ** n + 3, (n, pc)
        cases = "".join(f"    · exact {x[2 + j]}\n" for j in range(2 ** n - 1))
        out += f"""theorem uni_{n} {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ UniEval m {n} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}  refine ⟨_, by omega, s, cell m (fp + 5), ⟨?_, fun j hj => ?_⟩, ?_⟩
  · rw [{x[0]}]
    exact {x[1]}.symm
  · rw [{x[0]}, add_assoc, add_assoc]
    have hj : j < {2 ** n - 1} := by omega
    interval_cases j
{cases}  · rw [{x[-2]}]
    exact dotSum_of m (by decide) {x[-1]}

"""
    for n, pc in members(labels, "@function_eval_multilinear_coeffs_rev_n="):
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        script, x = read(path)
        cases, at = "", 2
        for k in range(n):
            addr = None
            if facts[at]["op"] == "add":  # where the coordinate is
                addr, at = x[at], at + 1
            copy, at = x[at], at + 1
            cases += f"    · have hj : j < {2 ** k} := hj\n      interval_cases j\n"
            for j in range(2 ** k):
                rules = ", ".join([copy, "h32", "mul_one"] + ([addr] if addr else []))
                cases += f"      · rw [{rules}] at {x[at + j]}\n"
                if addr is None:
                    cases += ("        rw [show cell m (fp + 3) + natToF (5 * 0) = cell m (fp + 3) "
                              "from add_zero _]\n")
                cases += f"        exact {x[at + j]}\n"
            at += 2 ** k
        assert at + 2 == len(x), (n, pc)
        out += f"""theorem coeffs_{n} (h32 : ef m 32 = 1) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ CoeffEval m {n} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}  refine ⟨_, by omega, s, cell m (fp + 5), ⟨?_, fun k hk j hj => ?_⟩, ?_⟩
  · rw [{x[0]}, {x[1]}, h32, mul_one]
  · rw [{x[0]}, add_assoc, add_assoc]
    interval_cases k
{cases}  · rw [{x[-2]}]
    exact dotSum_of m (by decide) {x[-1]}

"""
    return out + f"end {namespace}.Final\n"


def params(code, labels, namespace):
    """`div_ceil_dynamic` (utils.py) and a round's parameters (whir.py): `get_num_queries`,
    `get_query_grinding_bits`, `get_num_oods` and `get_folding_grinding`, lists the program
    has by rate and count of variables."""
    out = header(namespace, "Params", "`div_ceil_dynamic`, and the opening's parameters by rate "
                 "and count of variables", (), ["Guest.Params"])
    at = dict(map(tuple, labels))
    for b, pc in members(labels, "@function_div_ceil_dynamic_b="):
        base, count = code[pc + 1]["a"]["c"], 0
        while (code[base + 2 * count]["op"] == "add" and code[base + 2 * count]["c"] == m_(3)
               and code[base + 2 * count].get("res", {}).get("c") == (count + b - 1) // b):
            count += 1
        out += table(code, pc, f"div_ceil_{b}", f"**`div_ceil_dynamic`** by {b}: a table by the "
                     "dividend.", {}, lambda k, c, b=b: f"cell m (fp + 3) = natToF (({k} + {b - 1}) / {b})",
                     special={k: lambda facts, x: f"  exact ⟨_, by omega, s, {x[0]}.symm⟩\n"
                              for k in range(count)})
    rated = {}
    for kind, short in [("num_queries", "queries"), ("query_grinding_bits", "queryBits"),
                        ("num_oods", "oods"), ("folding_grinding", "foldBits")]:
        pre = f"@function_get_{kind}_const_log_inv_rate="
        lists = {}
        for name, pc in labels:
            if name.startswith(pre):
                r, nv = map(int, name[len(pre):].split("_n_vars="))
                path = run(code, pc)
                facts = [c for k, c in path if k == "fact"]
                assert facts[0] == {"op": "add", "a": {"c": 0}, "c": m_(2), "res": {"c": nv}}, name
                assert facts[1] == FRAME, name
                assert all(c["op"] == "add" and c["a"] == {"c": 0} and c["c"] == m_(4 + i)
                           for i, c in enumerate(facts[2:])), name
                lists[r, nv] = (pc, path, [c["res"]["c"] for c in facts[2:]])
        out += f"/-- `get_{kind}`: the lists, by rate and count of variables. -/\n"
        out += f"def {short} : ℕ → ℕ → List ℕ\n" + "".join(
            f"  | {r}, {nv} => [{', '.join(map(str, v))}]\n" for (r, nv), (_, _, v) in sorted(lists.items()))
        out += "  | _, _ => []\n\n"
        for (r, nv), (pc, path, vals) in sorted(lists.items()):
            script, x = read(path)
            cases = "".join(f"  · exact {x[2 + i]}.symm\n" for i in range(len(vals)))
            out += f"""theorem {short}_{r}_{nv} {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Listed m ({short} {r} {nv}) (cell m (fp + 3)) := by
{script}  refine ⟨_, by omega, s, fun i hi => ?_⟩
  rw [{x[1]}, add_assoc]
  have hi : i < {len(vals)} := hi
  interval_cases i
{cases}
"""
        for r in sorted({r for r, _ in lists}):
            nvs = sorted(nv for r2, nv in lists if r2 == r)
            rated[short, r] = nvs
            out += table(
                code, at[f"@function_get_{kind}_const_rate_log_inv_rate={r}"], f"{short}_rate_{r}",
                f"`get_{kind}` at rate {r}: a table by the count of variables.",
                {nv: (f"{short}_{r}_{nv} permute m", True) for nv in nvs},
                lambda k, c, r=r, short=short: f"Listed m ({short} {r} {k}) ({c[3]})")
    rates = sorted(r for short, r in rated if short == "oods")
    # ponytail: one rate a program; with more, the bounds on the count of variables are by rate
    (r,) = rates
    lo, hi = rated["oods", r][0], rated["oods", r][-1]
    out += table(
        code, at["@function_get_num_oods"], "oods_of",
        "`get_num_oods`: a table by the rate, of tables by the count of variables.",
        {r: (f"(fun s => oods_rate_{r} permute m nv {'hnl ' if lo else ''}hnh s "
             "(by rw [⟪2⟫]; exact hnv))", True)},
        lambda k, c: f"Listed m (oods {k} nv) ({c[3]})",
        lambda k: [("nv", "ℕ")] + ([("hnl", f"{lo} ≤ nv")] if lo else []) + [("hnh", f"nv < {hi + 1}")],
        late=lambda k: [("hnv", "cell m (fp + 3) = natToF nv")])
    return out + f"end {namespace}.Params\n"


def whir(code, labels, namespace):
    """`whir_round` (whir.py): a round of the opening, its sumcheck, the next commitment, the
    queries and the claim they leave."""
    out = header(namespace, "Whir", "`whir_round`: a round of the opening",
                 ["Sumloop", "Commit", "Stir", "Powers", "Dot"], ["Guest.Whir"])
    at = dict(map(tuple, labels))
    hm, hones, h32 = ("hm", "m.size ≤ 2 ^ 26"), ("hones", "Ones m"), ("h32", "ef m 32 = 1")
    hyps = [hm, hones, h32, ("bf", "ℕ"), ("ko", "ℕ"), ("bq", "ℕ"), ("kf", "ℕ"), ("nq", "ℕ"),
            ("ha", "WhirRound.Asks m bf ko bq kf nq fp")]
    callees = {
        at["@function_sumcheck_verify_with_grinding_degree=2"]: (
            "Sumloop.ground permute m hm hones h32 bf ha.hbf (by rw [⟪5⟫]; exact ha.bitsf)", True),
        at["@function_parse_commitment"]: (
            "(fun s => (Commit.parse permute m h32 ko ha.ko1 ha.ko5 s (by rw [⟪3⟫]; exact ha.ood))"
            ".imp fun _ => And.imp_right (And.imp_right And.left))",
            True),
        at["@function_sample_stir_indexes_and_fold"]: (
            "Stir.stir permute m hm h32 bq ha.hbq (by rw [⟪10⟫]; exact ha.bitsq) kf ha.hkf "
            "(by rw [⟪5⟫]; exact ha.fold) (by rw [⟪6⟫]; exact ha.pow)", True),
        at["@function_dot_product_ee_dynamic"]: (
            "Dot.dot_ee permute m (by refine WhirRound.count ha.ko1 ha.ko5 ha.ood ha.nq1 "
            "ha.nq400 ha.queries ?_; rw [⟪5⟫]; simp)", True)}
    sizes = sorted(n for n, _ in members(labels, "@function_powers_const_n=") if n & (n - 1) == 0)
    size = lambda k: next(n for n in sizes if n >= k)
    powers = dict(
        name="round_powers", spec=lambda k, c: f"Powers m {k} ({c[2]}) ({c[3]})",
        hyps=lambda k: [h32],
        callees={k: (f"(fun s => (Powers.powers_{size(k)} permute m h32 s).imp fun _ => "
                     f"And.imp_right (And.imp_right (powers_le m {k} (by decide))))", True)
                 for k in range(1, 401)})
    pc = at["@function_whir_round"]
    out += fn(code, pc, "round", "WhirRound", callees, hyps,
              " permute m Merkle.heights bf ko nq", [powers], True)
    return out + f"end {namespace}.Whir\n"


def opening(code, labels, namespace):
    """`whir_open` (whir.py): the rounds, a loop of `whir_round`."""
    out = header(namespace, "Open", "`whir_open`: the opening", ["Whir", "Params", "Final", "Expand", "Dot", "Sumloop", "ReceiveEf", "Stir"],
                 ["Guest.Open"])
    at, turns = dict(map(tuple, labels)), loops(labels)
    hm, hones, h32 = ("hm", "m.size ≤ 2 ^ 26"), ("hones", "Ones m"), ("h32", "ef m 32 = 1")
    shape = [hm, hones, h32, ("sh", "Shape"), ("ok", "sh.Ok")]

    # what the first round cuts the domain by: the side of `r == 0`
    cut, = {code[pc]["a"]["c"] for name, pc in labels if "@else_" in name and name.endswith("_line_82")}
    out += loop(code, turns[3, 50, 0], "rounds", "WhirRounds",
                {at["@function_whir_round"]: ("Whir.round permute m hm hones h32 _ _ _ _ _ ⟪pre⟫", True, "asks")},
                shape, f" permute m Merkle.heights {cut} sh FRAME", True, tables=[two_exp], joins=3,
                inv=2)
    # the count of variables a round after the first folds: what the list is filled with
    sub, = {code[pc + 1]["res"]["c"] for name, pc in labels if re.fullmatch(r"@if_\d+_line_37", name)}
    out += loop(code, turns[3, 37, 0], "fill", "Fill", {}, [], f" m {sub} FRAME", True)
    # the final polynomial at the last queries' points
    unis = [n for n, _ in members(labels, "@function_univariate_eval_on_base_n=")]
    lo, hi = unis[0], unis[-1] + 1
    uni = dict(name="finals_uni", callees={k: (f"Final.uni_{k} permute m", True) for k in unis},
               spec=lambda k, c: f"UniEval m {k} ({c[2]}) ({c[3]}) ({c[4]})")
    out += loop(code, turns[3, 119, 0], "finals", "Finals", {}, [h32], f" m {lo} {hi} FRAME", True,
                tables=[uni], inv=True)
    # the folds' challenges, one round's after another's
    out += loop(code, turns[3, 138, 0], "copy", "Copy", {}, [h32], " m FRAME", True)
    out += loop(code, turns[3, 136, 0], "concat", "Concat",
                {turns[3, 138, 0]: ("copy permute m h32", True)}, [h32], " m FRAME", True)
    out += loop(code, turns[3, 143, 0], "last", "Last", {}, [h32], " m FRAME", True)

    def eq_ext(res, a, b, base=False, index="index"):  # `poly_eq_.._to`, inline
        def close(k):
            def script(facts, x):
                assert [(c["op"], c.get("size")) for c in facts] == [("ext", k)], (k, facts)
                one = f"extVal_one, extA_{'base' if base else 'ef'}"
                term = f"(by rw [{one}]; exact {x[0]})" if k == 1 else x[0]
                return f"  exact ⟨_, by omega, s, eqProd_of m (by decide) {term}⟩\n"
            return script
        return lambda code, at, stride, arg: dict(
            name=f"eq_ext_{at}", callees={}, special={k: close(k) for k in range(1, 33)},
            index=index,
            spec=lambda k, c: (f"ef m (cell m (fp + {res})) = eqProd m {str(base).lower()} "
                               f"(cell m (fp + {a})) (cell m (fp + {b})) {k}"))
    # the weights of the commitment's points out of the domain
    expand = at["@function_expand_from_univariate_ext"]
    out += loop(code, turns[3, 147, 0], "oods", "Oods",
                {expand: ("(fun s => Expand.expand_ext permute m h32 _ ⟪pre⟫.1 ⟪pre⟫.2.1 s ⟪pre⟫.2.2)",
                          True, "asks")},
                [h32], " m FRAME", True, tables=[eq_ext(17, 16, 4)], inv=True)
    # a round's: of its points out of the domain, and of its queries
    out += loop(code, turns[3, 173, 0], "round_oods", "RoundOods",
                {expand: ("(fun s => Expand.expand_ext permute m h32 _ ⟪pre⟫.1 ⟪pre⟫.2.1 s ⟪pre⟫.2.2)",
                          True, "asks")},
                [h32], " m FRAME", True, tables=[eq_ext(20, 19, 5)], inv=True)
    bases = dict(members(labels, "@function_expand_from_univariate_base_const_n="))
    squares = lambda code, at, stride, arg: dict(
        name=f"squares_{at}", callees={k: (f"Expand.base_{k} permute m", True) for k in bases},
        spec=lambda k, c: f"Squares m {k} ({c[2]}) ({c[3]})")
    out += loop(code, turns[3, 188, 0], "round_queries", "RoundQueries", {}, [h32], " m FRAME", True,
                tables=[squares, eq_ext(20, 16, 4, True, "index1")], inv=True)
    # the rounds' claims, against the final value
    dot = at["@function_dot_product_ee_dynamic"]
    out += loop(code, turns[3, 164, 0], "carry", "Carry",
                {turns[3, 173, 0]: ("round_oods permute m h32 ⟪pre⟫", True, "asks"),
                 dot: [("Dot.dot_ee permute m ⟪pre⟫", True, "asks1"),
                       ("Dot.dot_ee permute m ⟪pre⟫", True, "asks3")],
                 turns[3, 188, 0]: ("round_queries permute m h32 ⟪pre⟫", True, "asks2")},
                [h32, ("sh", "Shape"), ("ok", "sh.Ok")], " m sh FRAME", True, inv=True)

    # `whir_open` itself, at the program's rate and count of variables
    (rate, nv), = {tuple(map(int, re.findall(r"\d+", name)[-2:])) for name, _ in labels
                   if name.startswith("@function_get_num_queries_const_log_inv_rate=")}
    pc = at["@function_whir_open"]
    first, less = code[pc]["a"]["c"], code[pc + 1]["a"]["c"]
    count = (nv - first - less + sub - 1) // sub
    coeffs = [n for n, _ in members(labels, "@function_eval_multilinear_coeffs_rev_n=")]
    (lo, hi), = [tuple(map(int, re.findall(r"\d+", name))) for name, _ in labels
                 if name.startswith("@function_fs_receive_ef_by_log_dynamic_")]
    assert (lo, hi) == (coeffs[0], coeffs[-1] + 1) == (unis[0], unis[-1] + 1)
    out += f"""/-- The opening's parameters. -/
def shape : Shape :=
  ⟨{nv}, {count}, [{', '.join(map(str, [first] + [sub] * count))}], Params.queries {rate} {nv},
    Params.queryBits {rate} {nv}, Params.oods {rate} {nv}, Params.foldBits {rate} {nv}⟩

theorem shape_ok : shape.Ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem shape_opens : Opens permute Merkle.heights {cut} shape {first} {less} {sub} {lo} {hi} := by
  refine ⟨shape_ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

"""
    hnv, hr = ("hnv", f"cell m (fp + 3) = natToF {nv}"), ("hr", f"cell m (fp + 4) = natToF {rate}")

    def by_rate(short):  # a round's parameters, a table by the rate with the one rate
        own = lambda t, items: (f"(⟨{rate}, le_rfl, by decide, hr⟩ :\n      ∃ k, {rate} ≤ k ∧ k < "
                                f"{rate + 1} ∧ cell m (fp + 4) = natToF k)")
        return lambda code, at, stride, arg: dict(
            name=f"open_{short}", index=own, late=lambda k: [hnv],
            callees={rate: (f"(fun s => Params.{short}_rate_{rate} permute m {nv} (by decide) "
                            "(by decide) s (by rw [⟪2⟫]; exact hnv))", True)},
            spec=lambda k, c: f"Listed m shape.{short} ({c[3]})")
    def last(code, at, stride, arg):
        # an entry reads the point itself, the last sumcheck's challenges: said with the value
        e = at + stride * min(coeffs)
        row = (f"cell m (cell m (fp + {code[e]['a']['m']}) + cell m (fp + {code[e]['c']['m']})"
               f" + 1) = cell m (fp + {code[e + 1]['res']['m']})")
        return dict(
            name="open_coeffs", hyps=lambda k: [h32],
            callees={k: (f"(fun s => (Final.coeffs_{k} permute m h32 s).imp fun _ h => And.intro "
                         f"h.1 (And.intro h.2.1 (And.intro (show {row} from by rw [← c0x0]; "
                         "exact c0x1) h.2.2)))", True) for k in coeffs},
            spec=lambda k, c: f"{row} ∧ CoeffEval m {k} ({c[2]}) ({c[3]}) ({c[4]})")
    sh = "shape shape_ok"
    opens = "shape (shape_opens permute)"
    out += fn(code, pc, "whir_open", "Open", {
        at[f"@function_div_ceil_dynamic_b={sub}"]: (
            f"(fun s => Params.div_ceil_{sub} permute m _ ⟪pre⟫.1.1 s ⟪pre⟫.1.2)", True, "asks"),
        at["@function_get_num_oods"]: (
            f"(fun s => Params.oods_of permute m {nv} (by decide) (by decide) {rate} (by decide) "
            "(by decide) s (by rw [⟪2⟫]; exact hr) (by rw [⟪3⟫]; exact hnv))", True),
        turns[3, 37, 0]: ("fill permute m", True),
        turns[3, 50, 0]: (f"rounds permute m hm hones h32 {sh} ⟪pre⟫.1", True, "asks1"),
        at["@function_sumcheck_verify_with_grinding_degree=2"]: (
            "Sumloop.ground permute m hm hones h32 _ ⟪pre⟫.1 ⟪pre⟫.2", True, "asks2"),
        at[f"@function_fs_receive_ef_by_log_dynamic_min_value={lo}_max_value={hi}"]: (
            f"(fun s => ReceiveEf.receive_ef_log_{lo}_{hi} permute m _ ⟪pre⟫.1 ⟪pre⟫.2.1 s ⟪pre⟫.2.2)",
            True, "asks3"),
        at["@function_sample_stir_indexes_and_fold"]: (
            "Stir.stir permute m hm h32 _ ⟪pre⟫.1 ⟪pre⟫.2.1 _ ⟪pre⟫.2.2.1 ⟪pre⟫.2.2.2.1 "
            "⟪pre⟫.2.2.2.2", True, "asks4"),
        turns[3, 119, 0]: ("finals permute m h32 ⟪pre⟫", True, "asks5"),
        at["@function_sumcheck_verify_degree=2"]: ("Sumloop.sumcheck permute m hones h32", True),
        turns[3, 136, 0]: ("concat permute m h32", True),
        turns[3, 143, 0]: ("last permute m h32", True),
        turns[3, 147, 0]: ("oods permute m h32 ⟪pre⟫", True, "asks6"),
        dot: ("Dot.dot_ee permute m ⟪pre⟫", True, "asks7"),
        turns[3, 164, 0]: (f"carry permute m h32 {sh} ⟪pre⟫", True, "asks8")},
        [hm, hones, h32, hnv, hr],
        f" permute m Merkle.heights {cut} {first} {less} {sub} {lo} {hi} {opens}",
        [by_rate("queries"), by_rate("queryBits"), by_rate("foldBits"), last], True)
    return out + f"end {namespace}.Open\n"


def gkr(code, labels, namespace):
    """`verify_gkr_quotient_step` (recursion.py): a layer of the GKR of a sum of fractions."""
    out = header(namespace, "Gkr", "`verify_gkr_quotient`: the GKR of a sum of fractions",
                 ["Sumcheck", "Receive", "Sample", "Eq", "EqMle"], ["Guest.Gkr"])
    at = dict(map(tuple, labels))
    if "@function_verify_gkr_quotient" not in at:  # (a program whose proofs hide has another)
        return out + f"end {namespace}.Gkr\n"
    receive_ = dict(members(labels, "@function_fs_receive_chunks_n_chunks="))
    hyps = [("hones", "Ones m"), ("h32", "ef m 32 = 1"), ("k", "ℕ"), ("hlo", "1 ≤ k"),
            ("hk", "k < 32"), ("harg", "cell m (fp + 3) = natToF k")]
    out += fn(code, at["@function_verify_gkr_quotient_step"], "step", "GkrStep", {
        at["@function_sumcheck_verify_reversed_helper_degree=3"]: (
            "(fun s => Sumcheck.rounds_3 permute m hones h32 k hk s (by rw [⟪3⟫]; exact harg))",
            True),
        receive_[3]: ("Receive.receive_3 permute m", False),
        at["@function_poly_eq_extension_dynamic_ret"]: (
            "(fun s => Eq.eq_ext permute m k hlo (by omega) s (by rw [⟪4⟫]; exact harg))", True),
        at["@function_compute_eq_mle_extension_n=1"]: ("EqMle.eq_mle_1 permute m h32", True),
    }, hyps, " permute m", mem=True)
    turn = loops(labels)[2, 701, 0]
    v = code[code[turn + 4]["dest"]["c"]]["a"]["c"]  # the first layer the loop checks
    out += loop(code, turn, "layers", "GkrLayers", {at["@function_verify_gkr_quotient_step"]: (
        "step permute m hones h32 _ ⟪pre⟫.1 ⟪pre⟫.2.1 ⟪pre⟫.2.2", True, "asks")},
        hyps[:2], f" permute m {v} FRAME", True, inv=True)
    sample_ = dict(members(labels, "@function_fs_sample_chunks_n_chunks="))
    pc = at["@function_verify_gkr_quotient"]
    chunks = next(k for k, to in receive_.items() if to == code[pc + 3]["dest"]["c"])
    count = 8 * chunks // 5  # the coefficients sent
    vars_ = count.bit_length() - 1
    assert count == 2 ** vars_ == v ** 0 * 2 ** v, (count, v)
    assert v == 5, v  # (what `Gkr.Spec` says is of five variables sent whole)

    def quots(kind, known, way):  # the quotients, each by its inverse: together
        out, kept, qs, i = "", [], [], 0
        while i < len(known):
            c, n = known[i]
            one = known[i - 1][0] if i else None
            if not (c and c["op"] == "ext" and (c["size"], c["kind"]) == (1, "dot")
                    and one and one["op"] == "add" and one["res"] == {"c": 32}
                    and one["c"] == c["res"]):
                kept.append(known[i])
                i += 1
                continue
            j, to = len(qs), known[i + 1][0]
            if not j:
                num, den, base = to["a"]["m"], c["a"]["m"], to["res"]["fp"]
                kept[-2:] = [(None, "hq")]
                eqs = "(add_zero _).symm (add_zero _).symm (add_zero _).symm"
            else:
                eqs = (f"{known[i - 4][1]} {known[i - 3][1]}\n    ((congrArg (fp + ·) (by decide : "
                       f"({to['res']['fp']} : F) = {base} + natToF (5 * {j}))).trans "
                       "(add_assoc _ _ _).symm)")
                del kept[-4:]
            assert to["res"] == {"fp": base + 5 * j}, (j, to)
            at_ = lambda a, j=j: f"cell m (fp + {a}) + natToF (5 * {j})"
            out += (f"  have q{j} : Gkr.Quot m ({at_(num)}) ({at_(den)}) "
                    f"(fp + {base} + natToF (5 * {j})) :=\n    Gkr.quot_of h32 {known[i - 1][1]} "
                    f"{n} {known[i + 1][1]} {eqs}\n")
            qs.append(f"q{j}")
            i += 2
        assert len(qs) == count, len(qs)
        at_ = lambda a: f"cell m (fp + {a}) + natToF (5 * j)"
        out += (f"  have hq : ∀ j < {count}, Gkr.Quot m ({at_(num)}) ({at_(den)}) "
                f"(fp + {base} + natToF (5 * j)) := by\n    intro j hj\n    interval_cases j\n"
                f"    exacts [{lines(qs, 6)}]\n")
        return out, kept
    out += fn(code, pc, "gkr", "Gkr", {
        receive_[chunks]: (f"Receive.receive_{chunks} permute m", False),
        sample_[(5 * v + 7) // 8]: (f"Sample.sample_{(5 * v + 7) // 8} permute m h32", False),
        at[f"@function_compute_eq_mle_extension_n={v}"]: (f"EqMle.eq_mle_{v} permute m h32", True),
        turn: ("layers permute m hones h32 (by unfold GkrLayers.Inv; exact "
               f"⟨{v}, nv, by decide, hlo, hnv, ⟪2⟫, ⟪6⟫.trans harg⟩)", True),
    }, hyps[:2] + [("h8", "ef m 8 = 0"), ("nv", "ℕ"), ("hlo", f"{v} ≤ nv"), ("hnv", "nv ≤ 32"),
                  ("harg", "cell m (fp + 3) = natToF nv")], " permute m", mem=True,
        bundle=quots)
    return out + f"end {namespace}.Gkr\n"


def piop(code, labels, namespace):
    """What `recursion` calls that the opening does not (fiat_shamir.py, utils.py,
    recursion.py)."""
    out = header(namespace, "Piop", "What the proof system's verifier calls",
                 ["Decompose", "Eq", "EqMle", "Sumcheck"],
                 ["Guest.Piop"])
    at = dict(map(tuple, labels))
    out += fn(code, at["@function_fs_observe_length=8"], "observe_8", "Observe", {}, [],
              " permute m")

    def bits(kind, known, way):  # the low 24 bits and the high 7, each a value by its bits
        x = [n for _, n in known]
        pair = lambda c: f"{x[1 + 2 * (c - 5)]} {x[2 + 2 * (c - 5)]}"
        out = f"  have lo0 := (Dec.one {pair(35)}).of_eq {x[64]}.symm\n"
        for i in range(1, 24):
            out += (f"  have lo{i} := Dec.cons {i} lo{i - 1} rfl {pair(35 - i)} "
                    f"{x[63 + 2 * i]} {x[64 + 2 * i]}\n")
        out += f"  have hi0 := Dec.one {pair(11)}\n"
        for i in range(1, 7):
            out += (f"  have hi{i} := Dec.cons {i} hi{i - 1} rfl {pair(11 - i)} "
                    f"{x[109 + 2 * i]} {x[110 + 2 * i]}\n")
        return out, [known[0], known[63], (None, "lo23"), (None, "hi6")] + known[123:]
    out += fn(code, at["@function_checked_decompose_bits"], "bits", "Bits", {}, [], bundle=bits)
    out += loop(code, loops(labels)[5, 778, 0], "zeros_turns", "ZerosLoop", {},
                [("h32", "ef m 32 = 1")], " m FRAME")
    out += fn(code, at["@function_mle_of_zeros_then_ones"], "zeros", "Zeros", {
        at["@function_checked_decompose_bits"]: ("bits permute m", True),
        loops(labels)[5, 778, 0]: ("zeros_turns permute m h32", True),
    }, [("h8", "ef m 8 = 0"), ("h32", "ef m 32 = 1"), ("nv", "ℕ"), ("hnv", "nv ≤ 32"),
        ("harg", "cell m (fp + 4) = natToF nv")],
        tables=[lambda *a: two_exp(*a, name="two_exp_values")])
    out += loop(code, loops(labels)[5, 798, 0], "pow2_turns", "Pow2Loop", {},
                [("h32", "ef m 32 = 1")], " m FRAME")
    for c, pc in members(labels, "@function_mle_of_zeros_then_ones_pow2_log_n_zeros="):
        out += fn(code, pc, f"zeros_pow2_{c}", "ZerosPow2",
                  {loops(labels)[5, 798, 0]: ("pow2_turns permute m h32", True)},
                  [("h8", "ef m 8 = 0"), ("h32", "ef m 32 = 1")], f" m {c}")

    def decs(code, base, stride, arg):  # `checked_decompose_bits_small_value`, inline
        return dict(name="prefix_bits", spec=lambda k, c: f"Dec (cells m ({c[3]}) {k}) ({c[2]})",
                    callees={k: (f"Decompose.decompose_{k} permute m", True)
                             for k in range(1, 31)})

    def eqs(code, base, stride, arg):  # `poly_eq_base_extension`, inline
        def close(k):
            return lambda facts, x: (
                "  exact ⟨_, by omega, s, eqProd_of m (by decide) "
                + (x[0] if k > 1 else f"(by rw [extVal_one, extA_base]; exact {x[0]})") + "⟩\n")
        return dict(name="prefix_eq", callees={}, index="index2",
                    spec=lambda k, c: "ef m (fp + 10) = eqProd m true (cell m (fp + 6)) "
                                      f"(cell m (fp + 4)) {k}",
                    special={k: close(k) for k in range(1, 33)})
    out += fn(code, at["@function_multilinear_location_prefix"], "location_prefix", "Prefix", {},
              [("nv", "ℕ"), ("hlo", "1 ≤ nv"), ("hnv", "nv ≤ 30"),
               ("harg", "cell m (fp + 3) = natToF nv")], tables=[decs, eqs])
    out += fn(code, at["@function_fingerprint_2"], "fingerprint_2", "Fingerprint", {},
              [("h32", "ef m 32 = 1")])

    def bits_of(name, index):  # `checked_decompose_bits_small_value`, inline
        return lambda code, base, stride, arg: dict(
            name=name, index=index, spec=lambda k, c: f"Dec (cells m ({c[3]}) {k}) ({c[2]})",
            callees={k: (f"Decompose.decompose_{k} permute m", True) for k in range(1, 31)})

    def columns(K):  # the products, unrolled, together; and the value of the low bits
        def bundle(kind, known, way):
            n = 2 ** K
            i0 = i = next(i for i, (c, _) in enumerate(known) if c and c["op"] == "ext")
            lo, low, to = (known[i][0][key][cell] for key, cell in
                           (("a", "m"), ("b", "m"), ("res", "fp")))
            hi = known[i + 1][0]["a"]["m"]
            at_ = lambda c, j: (f"((congrArg (fp + ·) (by decide : ({c} : F) = {to} + natToF "
                                f"(5 * {j}))).trans (add_assoc _ _ _).symm)")
            text, ps = "", []
            for w in range(n):
                add = "(add_zero _).symm"
                if w:
                    add, i = known[i][1], i + 1
                c1, c2 = known[i][0]["res"]["fp"], known[i + 1][0]["res"]["fp"]
                assert (c1, c2) == (to + 5 * w, to + 5 * (n + w)), (w, c1, c2)
                text += (f"  have p{w} := Columns.prod_at {w} {n} {add} "
                         f"{at_(c1, w) if w else add}\n    {at_(c2, f'({n} + {w})')} "
                         f"{known[i][1]} {known[i + 1][1]}\n")
                ps.append(f"p{w}")
                i += 2
            text += (f"  have hp : Columns.Prods m {n} (cell m (fp + {lo})) (cell m (fp + {hi})) "
                     f"(cell m (fp + {low})) (fp + {to}) := by\n    intro w hw\n"
                     f"    interval_cases w\n    exacts [{lines(ps, 6)}]\n")
            r = [name for _, name in known[i:]]
            text += f"  have r1 := Columns.low_one {r[0]} {r[1]} {r[2]}\n"
            for k in range(1, K):
                text += (f"  have r{k + 1} := Columns.low_step {k} r{k} {r[0]} "
                         f"{' '.join(r[5 * k - 2:5 * k + 3])}\n")
            return text, known[:i0] + [(None, "hp"), (None, f"r{K}")] + known[i + 5 * K - 2:]
        return bundle
    for cols, pc in members(labels, "@function_compute_column_prefixes_n_cols="):
        K = code[pc]["a"]["c"]
        hyps = [("h32", "ef m 32 = 1"), ("nv", "ℕ"), ("h1", "1 ≤ nv"), ("hlo", f"{K} ≤ nv"),
                ("hnv", "nv ≤ 30"), ("harg", "cell m (fp + 3) = natToF nv")]
        # (the lemma of the first index is not of the columns' count)
        index = lambda name, on: lambda t, items: (
            f"Columns.{name} m {K}{on}\n      "
            + lines([n for n, _ in hyps] + [n for _, n in items], 6, sep=""))
        out += fn(code, pc, f"columns_{cols}", "Columns", {
            at[f"@function_compute_eq_mle_extension_n={K}"]: (
                f"EqMle.eq_mle_{K} permute m h32", True),
            at["@function_poly_eq_base_extension_or_one"]: (
                f"(fun s => Eq.eq_base permute m h32 (nv - {K}) (by omega) s (by rw [⟪4⟫]; exact "
                f"eq_natToF_sub (b := {K}) hlo (harg.symm.trans c0x0)))", True),
        }, hyps, f" m {K} {cols - 1}",
            tables=[bits_of(f"columns_{cols}_first", index("index", "")),
                    bits_of(f"columns_{cols}_last", index("index2", f" {cols - 1}"))],
            bundle=columns(K))
    if "@function_sumcheck_verify_reversed_degree=11" in at:  # (the terminal node's only)
        out += fn(code, at["@function_sumcheck_verify_reversed_degree=11"], "sumcheck_11",
                  "Sumcheck11", {at["@function_sumcheck_verify_reversed_helper_degree=11"]: (
                      "(fun s => Sumcheck.rounds_11 permute m hones h32 k hk s "
                      "(by rw [⟪3⟫]; exact harg))", True)},
                  [("hones", "Ones m"), ("h32", "ef m 32 = 1"), ("k", "ℕ"), ("hk", "k < 32"),
                   ("harg", "cell m (fp + 3) = natToF k")], " permute m")
    pc = at["@function_mle_of_01234567_etc"]
    out += fn(code, pc, "mle_iota", "MleIota", {pc: ("ih (by omega) ⟪pre⟫", True, "asks")},
              [("h8", "ef m 8 = 0"), ("h32", "ef m 32 = 1")], tables=[two_exp], rec=True)
    return out + f"end {namespace}.Piop\n"


PRIME = 2130706433


def poseidon_constants():
    """The Poseidon table's constants, from the statement."""
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "LeanVMStatement")
    def read(path, name):
        body = re.search(rf"def {name} : [^=]*:= #?\[(.*?)\]\n\n",
                         open(os.path.join(here, path)).read() + "\n\n", re.S).group(1)
        if "[" in body:
            return [[int(x) for x in re.findall(r"\d+", row)]
                    for row in re.findall(r"\[(.*?)\]", body, re.S)]
        return [int(x) for x in re.findall(r"\d+", body)]
    air_ = "Verifier/PoseidonAirConstants.lean"
    return dict(mdsColumn=read("Poseidon.lean", "mdsColumn"),
                RC=read("PoseidonConstants.lean", "roundConstants"),
                **{n: read(air_, n) for n in ("sparseMI", "sparseFirstRow", "sparseV",
                                             "sparseFirstRoundConstants",
                                             "sparseScalarRoundConstants")})


def air(code, labels, namespace):
    """`evaluate_air_constraints_table_*` (written by the compiler, compilation.rs): the
    tables' constraints, at the columns' values, summed by the powers of a challenge."""
    out = header(namespace, "Air", "the tables' constraints, evaluated", [], ["Guest.Air"])
    at = dict(map(tuple, labels))
    hyps = [("h32", "ef m 32 = 1"), ("h8", "ef m 8 = 0")]

    ev, FL = "cell m (fp + 2)", "(List.take 110 (efs m (cell m (fp + 2)) (110 + 0)))"
    col = lambda i: f"ef m ({ev} + {5 * i})" if i else f"ef m ({ev})"
    lit = lambda xs: "[" + ", ".join(map(str, xs)) + "]"

    def rounds(done, val, given, ret, say):
        """The Poseidon table's: the statement's states are cells of the frame (found by their
        values at a random point, `poseidon_model`), each from the one before by the lemmas of
        `Air.lean`; then the constraints are written out over them."""
        K = poseidon_constants()
        cols, text, cut = given[2], "", set()
        where = {}
        for a in sorted(done, key=lambda a: done[a]["at"]):
            where.setdefault(val[a], []).append(a)
        tm = lambda a: f"ef m ({say(a)})"
        ls = lambda ts: "[" + ", ".join(ts) + "]"
        cases = lambda hs: f"(Air.all{len(hs)}\n      {lines(hs, 6, sep='')})"
        def cell(v, want=lambda i: True):
            return next(a for a in where[v] if want(done[a]))
        prod = lambda i: i["fact"]["kind"] == "dot" and not i["fact"]["be"] and i["fact"]["size"] == 1
        dot16 = lambda i: i["fact"]["size"] == 16
        text += "".join(
            f"  have g{i} : {FL}.getD {i} 0 = {col(i)} :=\n    "
            + ("rfl\n" if i else "(congrArg (ef m) (add_zero _))\n") for i in range(110))

        def full(tag, p, pv, r):  # a full round: the cubes, then the MDS product by forms
            nonlocal text
            rcs = K["RC"][16 * r:16 * r + 16]
            bv = [pow(pv[j] + rcs[j], 3, PRIME) for j in range(16)]
            bs = [cell(v, prod) for v in bv]
            for j, b in enumerate(bs):
                t, a = done[b]["a"], done[b]["b"]
                assert done[t]["a"] == done[t]["b"] == a and done[a]["base"] == [rcs[j]], (tag, j)
                text += (f"  have cu{tag}_{j} : {tm(b)} = Verifier.PoseidonAir.cube ({p[j]} + Verifier.const "
                         f"{rcs[j]}) :=\n    Air.cube_of {done[a]['name']} {done[t]['name']} "
                         f"{done[b]['name']}\n")
            qv = [sum(K["mdsColumn"][(i + 16 - j) % 16] * bv[j] for j in range(16)) % PRIME
                  for i in range(16)]
            last = max(done[b]["at"] for b in bs)
            qs = [cell(v, lambda i: i["at"] > last) for v in qv]
            form = {b: [int(u == j) for u in range(16)] for j, b in enumerate(bs)}
            B = ls(map(tm, bs))
            for j, b in enumerate(bs):
                text += (f"  have l{tag}_{b[1]} : {tm(b)} = Air.lin {B} {lit(form[b])} :=\n"
                         f"    Air.lin_var {B} (j := {j}) (by decide) (u := {lit(form[b])}) "
                         f"(by decide +kernel)\n")
            need, todo = [], list(qs)
            while todo:  # what the values are made of, back to the cubes
                x = todo.pop()
                if x in form or x in need:
                    continue
                need.append(x)
                i = done[x]
                todo += [y for y in (i["res"], i["b"]) + (() if i["fact"]["be"] else (i["a"],))
                         if y != x]
            H = lambda x: f"l{tag}_{x[1]}"
            for x in sorted(need, key=lambda a: done[a]["at"]):
                i = done[x]
                c, d = i["fact"], i["name"]
                if c["kind"] == "dot":  # a multiple
                    assert c["be"] and c["size"] == 1, c
                    form[x] = [i["base"][0] * u % PRIME for u in form[i["b"]]]
                    how = "smul", f"{H(i['b'])} (by decide +kernel) {d}"
                elif x == i["res"]:  # a sum
                    assert not c["be"], c
                    form[x] = [(u + v) % PRIME for u, v in zip(form[i["a"]], form[i["b"]])]
                    how = "add", f"{H(i['a'])} {H(i['b'])} (by decide +kernel) {d}"
                else:  # a difference
                    assert not c["be"], c
                    y = i["a"] if x == i["b"] else i["b"]
                    form[x] = [(u - v) % PRIME for u, v in zip(form[i["res"]], form[y])]
                    how = "sub", f"{H(i['res'])} {H(y)} (by decide +kernel) {d}"
                text += f"  have {H(x)} := Air.lin_{how[0]} (c := {lit(form[x])}) {how[1]}\n"
            q = ls(map(tm, qs))
            cut.update(qs)
            text += (f"  have M{tag} : Verifier.PoseidonAir.mds {B} = {q} :=\n"
                     f"    Air.mds_of _ _ {lit(lit(form[x]) for x in qs)}\n"
                     f"    (by decide +kernel) rfl {cases([H(x) for x in qs])}\n"
                     f"  have R{tag} : Verifier.PoseidonAir.fullRound {ls(p)} {r} = {q} :=\n"
                     f"    Air.full_of _ {B} _ {r} {lit(rcs)} (by decide +kernel) rfl\n"
                     f"    {cases([f'cu{tag}_{j}' for j in range(16)])} M{tag}\n")
            return list(map(tm, qs)), qv, f"R{tag}"
        fr = "Verifier.PoseidonAir.fullRound"

        def pair(p, pv, r):  # two full rounds
            mid, mv, one = full(r, p, pv, r)
            q, qv, two = full(r + 1, mid, mv, r + 1)
            return q, qv, f"{one}, {two}"
        block = lambda lo: ([col(lo + i) for i in range(16)], cols[lo:lo + 16])
        for r in range(2):
            p, pv = block(10 if r == 0 else 26)
            q, qv, by = pair(p, pv, 2 * r)
            text += (f"  have RR{r} : Verifier.PoseidonAir.fullRound (Verifier.PoseidonAir.fullRound (Vm.Pos.blk {FL} "
                     f"{r}) {2 * r}) {2 * r + 1} =\n      {ls(q)} := by\n"
                     f"    rw [show Vm.Pos.blk {FL} {r} = {ls(p)} from rfl, {by}]\n")
        # the state the partial rounds start from
        p, pv = block(42)
        av = [(pv[j] + K["sparseFirstRoundConstants"][j]) % PRIME for j in range(16)]
        as_ = [cell(v, lambda i: i["base"] == [K["sparseFirstRoundConstants"][av.index(v)]])
               for v in av]
        sv = [sum(x * y for x, y in zip(av, row)) % PRIME for row in K["sparseMI"]]
        ss = [cell(v, dot16) for v in sv]
        cut.update(ss)
        text += (f"  have ZA : List.zipWith (· + ·) {ls(p)}\n      (Verifier.PoseidonAir.row "
                 f"Verifier.PoseidonAir.sparseFirstRoundConstants) = {ls(map(tm, as_))} :=\n"
                 f"    Air.zip_add_of _ _ _ rfl rfl rfl {cases([done[a]['name'] for a in as_])}\n"
                 f"  have SP0 : Vm.Pos.sp {FL} 0 = {ls(map(tm, ss))} := by\n"
                 f"    show Vm.Pos.spInit (Vm.Pos.blk {FL} 2) = _\n"
                 f"    rw [show Vm.Pos.blk {FL} 2 = {ls(p)} from rfl]\n"
                 f"    exact Air.spInit_of _ _ _ ZA rfl {cases([done[a]['name'] for a in ss])}\n")
        for r in range(20):  # the partial rounds
            x = cols[58 + r]
            row0 = done[cell(sum(a * b for a, b in zip(
                [(x + K["sparseScalarRoundConstants"][r]) % PRIME if r < 19 else x] + sv[1:],
                K["sparseFirstRow"][r])) % PRIME, dot16)]
            fst = row0["b"]  # (the first of the row the product is with)
            assert all(("fp", fst[1] + 5 * j) == ss[j] for j in range(1, 16)), r
            fv, ft, fa, ro = val[fst], tm(fst), fst, row0["name"]
            if r < 19:
                text += (f"  have FS{r} : Vm.Pos.first {FL} {r} = {ft} :=\n"
                         f"    Air.first_of _ (by decide) rfl g{58 + r} {done[fst]['name']}\n")
            else:  # (the last has no constant: it is the column, of which the row has a copy)
                ft, fa, ro = col(58 + r), ("in", 2, 5 * (58 + r)), f"ro{r}"
                text += (f"  have FS{r} : Vm.Pos.first {FL} {r} = {ft} := g{58 + r}\n"
                         f"  have {ro} := {row0['name']}\n"
                         f"  rw [show {tm(fst)} = {ft} from by rw [{done[fst]['name']}, h32, mul_one]] "
                         f"at {ro}\n")
            nv = [row0 and val[row0["res"]]] + [(sv[j] + fv * K["sparseV"][r][j - 1]) % PRIME
                                                 for j in range(1, 16)]
            ns, axs = [row0["res"]], []
            for j in range(1, 16):
                n = cell(nv[j], lambda i: i["at"] > row0["at"] and i["fact"]["kind"] == "add")
                i = done[n]
                w = i["b"] if i["a"] == ss[j] else i["a"]
                assert {i["a"], i["b"]} == {ss[j], w} and done[w]["b"] == fa and done[w][
                    "base"] == [K["sparseV"][r][j - 1]], (r, j, i, done[w])
                text += (f"  have ax{r}_{j} : {tm(n)} = {tm(ss[j])} + {ft} * Verifier.const "
                         f"{K['sparseV'][r][j - 1]} :=\n    Air.axpy_of{'' if i['a'] == ss[j] else chr(39)} "
                         f"{done[w]['name']} {i['name']}\n")
                ns.append(n)
                axs.append(f"ax{r}_{j}")
            text += (f"  have SP{r + 1} : Vm.Pos.sp {FL} {r + 1} = {ls(map(tm, ns))} := by\n"
                     f"    show Vm.Pos.spStep {FL} {r} (Vm.Pos.sp {FL} {r}) = _\n    rw [SP{r}]\n"
                     f"    exact Air.spStep_of _ _ _ {r} _ FS{r} rfl rfl (by decide) {ro}\n"
                     f"      {cases(axs)}\n")
            ss, sv = ns, nv
            cut.update(ss)
        q, qv, by = pair(list(map(tm, ss)), sv, 24)  # the last full rounds
        text += (f"  have RR24 : {fr} ({fr} (Vm.Pos.sp {FL} 20) 24) 25 =\n      {ls(q)} := by\n"
                 f"    rw [SP20, {by}]\n")
        p, pv = block(78)
        q, qv, by = pair(p, pv, 26)
        text += (f"  have LAST : Vm.Pos.last {FL} = {ls(q)} := by\n"
                 f"    show {fr} ({fr} (Vm.Pos.slice {FL} 78 16) 26) 27 = _\n"
                 f"    rw [show Vm.Pos.slice {FL} 78 16 = {ls(p)} from rfl, {by}]\n")
        # the sum, written out over the states' cells
        todo, seen, final = [ret[0]], set(), []
        while todo:
            x = todo.pop()
            if x in seen or x not in done or x in cut:
                continue
            seen.add(x)
            i = done[x]
            final.append(i["name"])
            for y in (i["res"], i["b"]) + (() if i["fact"]["be"] else (i["a"],)):
                if y[0] == "fp":
                    todo += [("fp", y[1] + 5 * j) for j in range(i["fact"]["size"])]
        al, be = "cell m (fp + 3)", "cell m (fp + 4)"
        row = lambda base, n: "[" + ", ".join(f"ef m ({base} + {5 * i})" for i in range(n)) + "]"
        text += (f"  have spec : Air.Spec Verifier.poseidonTable 16 m fp := by\n"
                 f"    have al : efs m ({al}) 96 =\n        {row(al, 96)} := rfl\n"
                 f"    have be : efs m ({be}) 16 =\n        {row(be, 16)} := rfl\n"
                 f"    show ef m (cell m (fp + 5)) = Verifier.dotProduct (efs m ({al}) 96)\n"
                 f"      (Verifier.poseidonConstraints {FL}\n"
                 f"        (List.drop 110 (efs m ({ev}) (110 + 0))) (efs m ({be}) 16))\n"
                 f"    rw [Vm.Pos.constraints_eq, al, be, {ret[1][0]}]\n"
                 f"    simp only [Vm.Pos.rest, Vm.Pos.outs, Vm.Pos.slice, Vm.Pos.nuA, Vm.Pos.ds, RR0, RR1,\n"
                 f"      RR24, LAST, {lines([f'SP{r}' for r in range(20)], 6)},\n"
                 f"      {lines([f'g{i}' for i in range(110)], 6)},\n"
                 f"      Verifier.busColumns, Verifier.fingerPrint, List.range, List.range.loop,\n"
                 f"      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.zipWith,\n"
                 f"      List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,\n"
                 f"      List.nil_append, List.append_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT,\n"
                 f"      ↓reduceIte, add_zero]\n"
                 f"    simp only [{lines(sorted(final, key=lambda d: int(d[1:])), 6)},\n"
                 f"      h8, h32, ofBase_one, add_zero]\n"
                 f"    simp only [Verifier.const, Verifier.dotProduct, Verifier.sum, List.zipWith,\n"
                 f"      List.foldl, List.getLastD, List.getLast, Verifier.PoseidonAir.cube]\n"
                 f"    ring\n")
        return text

    def evaluated(table, constraints, flat, shift, count, betas, defs, more, poseidon=False):
        """The code is a line of sums and products in the frame: each gives one new value (a
        difference is a sum read backwards). They are named in turn, and the last is the
        statement's sum when both are written out."""
        ins = {2: "cell m (fp + 2)", 3: "cell m (fp + 3)", 4: "cell m (fp + 4)"}
        listed = lambda base, n, lo=0: (
            "[" + ", ".join(f"ef m ({base} + {5 * (lo + i)})" for i in range(n)) + "]")

        def bundle(kind, known, way):
            ptr, text, names, done = {}, "", [], {}
            rng = random.Random(1)  # the values at a random point: to tell cells apart
            given = {2: [rng.randrange(PRIME) for _ in range(flat + shift)],
                     3: [rng.randrange(PRIME) for _ in range(count)],
                     4: [rng.randrange(PRIME) for _ in range(betas)]}
            val = {("c", 8): 0, ("c", 32): 1}
            def at(a, i=0):
                return given[a[1]][a[2] // 5 + i] if a[0] == "in" else val.get(
                    (a[0], a[1] + 5 * i) if a[0] == "fp" else a)
            def at_(o):  # an operand's address, and how the fact is brought to it
                if "m" in o and o["m"] in ins:
                    return ("in", o["m"], 0), []
                if "m" in o:
                    return ptr[o["m"]]
                return (("fp", o["fp"]) if "fp" in o else ("c", o["c"])), []
            say = lambda a: (f"fp + {a[1]}" if a[0] == "fp" else str(a[1]) if a[0] == "c"
                             else ins[a[1]] + (f" + {a[2]}" if a[2] else ""))
            based = lambda a: ((ins[a[1]], a[2], "rfl" if a[2] else "(add_zero _).symm")
                               if a[0] == "in" else ("fp", a[1], "rfl"))
            def const(k, one=False):  # a cell of the frame that is a constant, as the statement's
                nonlocal text
                v, (w,) = ptr[k][0][1], ptr[k][1]
                if (v != 1 or one) and w.startswith("← "):
                    text += f"  have k{k} : cell m (fp + {k}) = natToF {v} := {w[2:]}.symm\n"
                    ptr[k] = (ptr[k][0], [f"k{k}"])
                return v
            for c, name in known:
                if c is None:
                    continue
                if c["op"] == "add":
                    if "m" not in c["res"]:  # a cell is a constant
                        assert c["a"] == {"c": 0}, c
                        ptr[c["c"]["m"]] = (("c", c["res"]["c"]), [f"← {name}"])
                        continue
                    k, off = c["res"]["m"], c["a"]["c"]
                    if "fp" in c["c"]:  # a cell is an address: the frame's,
                        ptr[k] = (("fp", off), [name])
                    elif c["c"]["m"] in ins:  # an input's,
                        ptr[k] = (("in", c["c"]["m"], off), [name])
                    else:  # or the frame's again, from another
                        (space, at0), (w,) = ptr[c["c"]["m"]]
                        assert space == "fp", c
                        text += (f"  have q{k} : cell m (fp + {k}) = fp + {at0 + off} := by\n"
                                 f"    rw [{name}, {w}, add_assoc]; exact congrArg (fp + ·) (by decide)\n")
                        ptr[k] = (("fp", at0 + off), [f"q{k}"])
                    continue
                assert c["op"] == "ext", c
                (a, wa), (b, wb), (res, wr) = at_(c["a"]), at_(c["b"]), at_(c["res"])
                ways, size, d = wa + wb + wr, c["size"], f"d{len(names)}"
                if c["be"]:  # (cells of the base field: constants)
                    assert a[0] == "fp", c
                    rows = [const(a[1] + i, size > 1) for i in range(size)]
                    if size == 1:
                        ways += ptr[a[1]][1]
                ways = list(dict.fromkeys(ways))
                if ways:
                    text += f"  simp only [{', '.join(ways)}] at {name}\n"
                new = [x for x in ([res, b] if c["be"] else [res, a, b])
                       if x[0] == "fp" and x not in done]
                assert len(set(new)) == 1, (c, new)
                A = rows if c["be"] else [at(a, i) for i in range(size)]
                B = [at(b, i) for i in range(size)]
                val[new[0]] = (
                    sum(x * y for x, y in zip(A, B)) if c["kind"] == "dot"
                    else A[0] + B[0] if new[0] == res
                    else at(res) - (A[0] if new[0] == b else B[0])) % PRIME
                if size > 1:
                    assert new[0] == res and c["kind"] == "dot", c
                    (bb, cb, hb) = based(b)
                    row_ = lambda base, lo: (
                        "[" + ", ".join(f"ef m ({base} + {lo + 5 * i})" for i in range(size)) + "]")
                    row = row_(bb, cb)
                    if c["be"]:
                        ks = lines([ptr[a[1] + i][1][0] for i in range(size)], 8)
                        text += (f"  have {d} : ef m ({say(res)}) = Verifier.dotProduct\n      {row}\n"
                                 f"      [{', '.join(f'Verifier.const {v}' for v in rows)}] :=\n"
                                 f"    Air.dotb_at m (by decide) {a[1]} {cb} {hb} {name} {rows}\n"
                                 f"      (by intro j hj; interval_cases j\n          exacts [{ks}])\n")
                    else:
                        (ba, ca, ha) = based(a)
                        text += (f"  have {d} : ef m ({say(res)}) = Verifier.dotProduct "
                                 f"{row_(ba, ca)}\n      {row} :=\n"
                                 f"    Air.dot_at m (by decide) {ca} {cb} {ha} {hb} {name}\n")
                elif new[0] == res:
                    text += f"  have {d} := {name}\n"
                else:
                    assert c["kind"] == "add", c
                    text += (f"  have {d} := eq_sub_of_add_eq{chr(39) if new[0] == b else ''} "
                             f"{name}.symm\n")
                done[new[0]] = dict(name=d, fact=c, a=a, b=b, res=res, at=len(names),
                                    base=rows if c["be"] else None)
                names.append(d)
            if poseidon:
                return text + rounds(done, val, given, ptr[5], say), [(None, "spec")]
            ev = ins[2]
            text += (f"  have spec : Air.Spec {table} {betas} m fp := by\n"
                     f"    have fl : List.take {flat} (efs m ({ev}) ({flat} + {shift})) =\n"
                     f"        {listed(ev, flat)} := rfl\n"
                     f"    have nx : List.drop {flat} (efs m ({ev}) ({flat} + {shift})) =\n"
                     f"        {listed(ev, shift, flat)} := rfl\n"
                     f"    have al : efs m ({ins[3]}) {count} =\n        {listed(ins[3], count)} := rfl\n"
                     f"    have be : efs m ({ins[4]}) {betas} =\n        {listed(ins[4], betas)} := rfl\n"
                     f"    show ef m (cell m (fp + 5)) = Verifier.dotProduct (efs m ({ins[3]}) {count})\n"
                     f"      ({constraints} (List.take {flat} (efs m ({ev}) ({flat} + {shift})))\n"
                     f"        (List.drop {flat} (efs m ({ev}) ({flat} + {shift}))) (efs m ({ins[4]}) {betas}))\n"
                     f"    rw [fl, nx, al, be, {ptr[5][1][0]}]\n"
                     f"    simp only [{lines(names, 6)}, h8, h32, ofBase_one, add_zero]\n"
                     f"    simp only [{', '.join(defs)}]\n"
                     f"    simp only [Verifier.const,\n"
                     f"      Verifier.dotProduct, Verifier.sum, List.zipWith, List.foldl, List.getD_cons_zero,\n"
                     f"      List.getD_cons_succ, List.getLastD, List.getLast, List.cons_append, List.nil_append"
                     f"{''.join(', ' + x for x in more)}]\n"
                     f"    ring\n")
            return text, [(None, "spec")]
        return bundle
    tables = [("Verifier.executionTable", "Verifier.executionConstraints", 20, 2, 14, 16,
               ["Verifier.executionConstraints", "Verifier.busColumns", "Verifier.fingerPrint",
                "Air.const_half"], []),
              ("Verifier.extensionTable", "Verifier.extensionConstraints", 29, 13, 35, 16,
               ["Verifier.extensionConstraints", "Verifier.quinticMul", "Verifier.busColumns",
                "Verifier.fingerPrint"],
               ["List.range", "List.range.loop", "List.map_cons", "List.map_nil", "Nat.reduceAdd",
                "Nat.reduceEqDiff", "↓reduceIte"]),
              ("Verifier.poseidonTable", "Verifier.poseidonConstraints", 110, 0, 96, 16, [], [],
               True)]
    for k, (table, *shape) in enumerate(tables):
        pc = at.get(f"@function_evaluate_air_constraints_table_{k}")
        if pc is not None:
            out += fn(code, pc, f"table_{k}", "Air", {}, hyps, f" {table} {shape[4]} m",
                      bundle=evaluated(table, *shape))
    pc = at.get("@function_evaluate_air_constraints")
    if pc is not None:
        def evaluators(code, base, stride, arg):  # the table's evaluator, by the table
            return dict(name="evaluators", index="index", hyps=lambda k: hyps,
                        spec=lambda k, c: (f"Air.Eval (Air.table {k}) 16 m ({c[2]}) ({c[3]}) "
                                           f"({c[4]}) ({c[5]})"),
                        callees={k: (f"(fun s => (table_{k} permute m h32 h8 s).imp fun _ => "
                                     "And.imp_right (And.imp_right Air.Spec.eval))", True)
                                 for k in range(3)})
        out += fn(code, pc, "evaluate", "Evaluate", {},
                  hyps + [("k", "ℕ"), ("hk", "k < 3"), ("harg", "cell m (fp + 2) = natToF k")],
                  tables=[evaluators])
    return out + f"end {namespace}.Air\n"


# Point width and offset of the first full sponge state in the compiled frame.
PCD_REDUCTION_DOMAIN = int.from_bytes(b"PCR1", "big")
REDUCTION_LAYOUT: dict[str, tuple[int, int]] = {
    "reduce_bytecode_claims": (21, 542),
    "reduce_original_bytecode_claims": (22, 568),
}
InstructionFacts = list[tuple[dict | None, str]]


def claim_chunks(width: int) -> int:
    """A claim contains the point and one value, each using five base cells."""
    return (5 * (width + 1) + 7) // 8


def reduction_chunks(n: int, known: InstructionFacts, final: bool) -> str:
    """One padded claim, either in the loop or the inlined final iteration."""
    facts, x = zip(*known)
    chunks = claim_chunks(n)
    pad = 8 * chunks - 5 * (n + 1)
    pos = [j for j, c in enumerate(facts) if c and c["op"] == "poseidon"]
    assert len(pos) == chunks and pos[0] == 5 + pad, ("claim padding", n, pos)
    assert all(facts[j]["half"] for j in pos[:-1]) and facts[pos[-1]]["half"] != final
    base = operand([], facts[pos[0]]["b"])
    zeros = ", ".join(x[4:4 + pad])
    script = f"""  have pad := ClaimReduction.padded m (n := {n}) (t := {chunks}) (b := {base}) rfl (by
    change cells m ({base} + {5 * (n + 1)}) {pad} = [{", ".join(["0"] * pad)}]
    simp only [cells, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, guest_code, {zeros}])
  have block := ClaimReduction.first m permute {x[pos[0]]}
"""
    first = pos[0]
    for j in pos[1:]:
        if final and j == pos[-1]:
            # The last chunk is absorbed after copying eight cells by two overlapping EFs.
            u = pos[-2] + 2
            script += f"""  simp only [h32, mul_one] at {x[u]} {x[u+2]}
  have cap := cells_eight_of_ef m (by simp only [guest_code]) {x[u+1]} {x[u]} {x[u+2]}
  have block := ClaimReduction.Prefix.full m permute block {x[j]} cap.symm {x[u+10]}
"""
        else:
            eqs = closure(facts[first - 1:j], cells(facts[j]))
            rules = ", ".join(x[first - 1 + i] for i in eqs)
            script += f"""  simp only [{rules}, guest_code] at {x[j]}
  have block := ClaimReduction.Prefix.more m permute block {x[j]} rfl rfl
"""
    if not final:
        script += f"""  simp only [{x[-2]}, {x[first-1]}, guest_code] at {x[-1]}
  unfold ClaimReduction.Prefix at block
  rw [← {x[-1]}] at block
"""
    return script + f"  rw [← pad, ← {x[1]}, ← {x[3]}, {x[0]}, {x[2]}] at block\n"


def reduction_scan(n: int, job: str, kind: str, known: InstructionFacts,
                   way: str) -> tuple[str, InstructionFacts]:
    if kind == "ret":
        return "", known
    assert way == "o"
    # Drop the test and keep the frame transfer for loop().
    stop = -7 if job == "values" else -8
    item = known[5:stop]
    tail = known[stop:]
    if job == "hashes":
        proof, result = reduction_chunks(n, item, False), "block"
    else:
        x = [name for _, name in item]
        result = x[-1]
        rules = x[-2:1:-1] + [f"← {x[1]}", x[0]]
        proof = f"  rw [{', '.join(rules)}] at {result}\n"
    if job == "values":
        tail = tail + tail[-1:]  # the bound is the fifth slot
    return proof, [(None, result), *tail]


def reduction_return(n: int, offset: int, masked: bool, kind: str, known: InstructionFacts,
                     way: str) -> tuple[str, InstructionFacts]:
    """Connect the three loops, two dot products and sumcheck through their argument cells."""
    assert kind == "ret" and not way
    facts, x = zip(*known)
    hashes, idx, _, _, index_eq, powers, vals, dot, rounds, eqs, weight = (
        j for j, c in enumerate(facts) if c is None)
    # The seven hint cells replace seven zero checks in the masked step.
    seed = 19 if masked else 26
    assert hashes == seed + 9 and len(known) == weight + 3 * n + 3, ("reduction layout", n)
    full, = (j for j, c in enumerate(facts) if c and c["op"] == "poseidon" and not c["half"])
    assert facts[full]["res"] == {"fp": offset}, ("sumcheck state", n, facts[full])
    start = facts[seed]
    assert start and start["op"] == "poseidon" and start["half"]
    iv = operand([], start["a"])
    count = operand([], start["b"])
    copied = [("← " if i % 2 else "") + x[i] for i in range(1, 17)]
    zeros = "".join(", ← " + a for a in x[18:seed - 1])
    mode = str(masked).lower()
    select = "↓reduceIte" if masked else "Bool.false_eq_true, ↓reduceIte"
    script = f"""  have iv : cells m ({iv}) 8 = (ClaimReduction.initial m {mode} fp).iv := by
    rw [ClaimReduction.initial, ClaimReduction.startAt, ClaimReduction.ivFor, cells_eight, cells_eight]
    simp only [ClaimReduction.domain, {select}, List.modifyHead, guest_code,
      {lines(copied, 6)}]
  have count : cells m ({count}) 8 = (ClaimReduction.initial m {mode} fp).block K := by
    rw [cells_eight]
    simp only [guest_code, {x[17]}, harg{zeros}]
    rfl
  have init := pos_half permute m {x[seed]}
  rw [iv, count, ← {x[seed-1]}, ← {x[seed+1]}, ← {x[seed+2]}] at init
  have step := {x[hashes]} {x[hashes-5]}
  simp only [ClaimReduction.hashes, {x[hashes-4]}, {x[hashes-2]}, {x[hashes-1]}] at step
"""
    script += reduction_chunks(n, known[hashes + 1:full + 1], True)
    script += f"""  have idx : {x[idx]} = K := natToF_inj (by unfold P; omega) (by unfold P; omega)
    ({x[index_eq]}.symm.trans harg)
  rw [idx, {x[full+2]}, {x[full-1]}] at {x[powers]}
  have vals := {x[vals]} {x[vals-4]}
  simp only [ClaimReduction.values, {', '.join(x[vals-3:vals])}] at vals
  have firstDot := ClaimReduction.dot m hhi ({x[dot-1]}.trans harg) {x[dot]}
  rw [{', '.join(x[dot-4:dot-1])}] at firstDot
  rw [PlainSumcheck.Spec, {', '.join(x[rounds-3:rounds])},
    {', '.join(x[rounds+1:rounds+4])}, {x[full-1]}] at {x[rounds]}
  have eqs := {x[eqs]} {x[eqs-5]}
  simp only [ClaimReduction.weights, {', '.join(x[eqs-4:eqs])}] at eqs
  have secondDot := ClaimReduction.dot m hhi ({x[weight-1]}.trans harg) {x[weight]}
  rw [{', '.join(x[weight-4:weight-1])}, {x[weight-5]}] at secondDot
"""
    # The output point is copied coordinate by coordinate, then the quotient.
    point = operand([], facts[weight + 3]["a"])
    for i in range(n):
        j = weight + 3 + 3 * i
        rules = list(x[j - 2:j]) if i else []
        script += f"  rw [{', '.join([*rules, 'h32', 'mul_one'])}] at {x[j]}\n"
    script += f"""  have point : efs m (cell m (fp + 4)) {n} = efs m ({point}) {n} := by
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    interval_cases i <;> simp only [Nat.reduceMul, guest_code, add_zero] <;> with_reducible assumption
  rw [{x[-2]}, {x[weight+1]}, h32, mul_one] at {x[-1]}
  rw [← {x[-1]}] at {x[weight+2]}
"""
    args = [str(claim_chunks(n) - 1), "(by decide)", "rfl", "init", x[hashes-6], "step", "block",
            x[powers], "vals", "firstDot", x[rounds], "eqs", "secondDot", "point", x[weight + 2]]
    return script, [(None, arg) for arg in args]


def reduce(code: list[dict], labels: list[list], namespace: str) -> str:
    """The reductions of bytecode claims (binary_node.py, pcd_info.py) on two to four claims."""
    out = header(namespace, "Reduce", "the reduction of two to four bytecode claims",
                 ["Powers", "Dot", "Sumloop"], ["Guest.ClaimReduction"])
    at, names = dict(map(tuple, labels)), {pc: n for n, pc in labels}
    h32 = ("h32", "ef m 32 = 1")
    hyps = [("hones", "Ones m"), h32, ("K", "ℕ"), ("hlo", "2 ≤ K"), ("hhi", "K ≤ 4"),
            ("harg", "cell m (fp + 3) = natToF K")]
    sizes = sorted(n for n, _ in members(labels, "@function_powers_const_n=") if n & (n - 1) == 0)
    size = lambda k: next(n for n in sizes if n >= k)
    done = set()
    for name, (n, offset) in REDUCTION_LAYOUT.items():
        pc = at.get("@function_" + name)
        if pc is None:  # (the second is the node's only)
            continue
        domain = code[pc + 2]["a"]["c"]
        assert domain in (1, PCD_REDUCTION_DOMAIN), ("reduction domain", name, domain)
        masked = domain == PCD_REDUCTION_DOMAIN
        # the powers of the claims' combination, by their count
        powers = lambda *a, name=name: dict(
            name=f"{name}_powers", spec=lambda k, c: f"Powers m {k} ({c[2]}) ({c[3]})",
            hyps=lambda k: [h32],
            index=lambda t, items: ("(⟨K, hlo, by omega, harg⟩ :\n      ∃ k, 2 ≤ k ∧ k < 5 ∧ "
                                    "cell m (fp + 3) = natToF k)"),
            callees={k: (f"(fun s => (Powers.powers_{size(k)} permute m h32 s).imp fun _ => "
                         f"And.imp_right (And.imp_right (ClaimReduction.powers_prefix m "
                         f"(k := {k}) (t := {size(k)}) (by decide))))", True)
                     for k in (2, 3, 4)})
        callees = {
            at["@function_dot_product_ee_dynamic"]: (
                "Dot.dot_ee permute m (Or.inr ⟨K, by omega, by omega, by rw [⟪5⟫]; exact harg⟩)",
                True),
            at["@function_sumcheck_verify_degree=2"]: ("Sumloop.sumcheck permute m hones h32", True)}
        jobs = iter(["hashes", "values", "weights"])
        for kind, c in run(code, pc, tables=[powers]):
            if kind == "call" and names[c["to"]].startswith("@function_@loop_"):
                job = next(jobs)
                if c["to"] not in done:
                    params = f"m permute {n} {claim_chunks(n)}" if job == "hashes" else f"m {n}"
                    out += loop(code, c["to"], f"turns_{c['to']}", "ClaimReduction.Scan", {},
                                on=f" m (ClaimReduction.{job} {params} FRAME)",
                                bundle=partial(reduction_scan, n, job))
                    done.add(c["to"])
                callees[c["to"]] = (f"turns_{c['to']} permute m", True)
        assert next(jobs, None) is None
        out += fn(code, pc, name, "ClaimReduction", callees, hyps,
                  on=f" m permute {n} {offset} {str(masked).lower()}", tables=[powers],
                  bundle=partial(reduction_return, n, offset, masked))
    return out + f"end {namespace}.Reduce\n"


def terms_of(labels):
    """The theorems of the functions the readers of a proof call, by name: of what the frame
    is given that is the code's, the term and whether it gives a count of steps."""
    given = lambda k: f"(by rw [⟪{k}⟫]; rfl)"  # what a frame is given that is the code's
    terms = {  # the calls' theorems, by what the frame is given that is the code's
        "fs_observe_length=8": lambda c: ("Piop.observe_8 permute m", True),
        "get_num_oods": lambda c: (
            f"(fun s => Params.oods_of permute m {c[3]} (by decide) (by decide) {c[2]} "
            f"(by decide) (by decide) s {given(2)} {given(3)})", True),
        "parse_commitment": lambda c: (
            # (the count of answers out of the domain is the list's first: by name)
            "(fun s => Commit.parse permute m h32 1 (by decide) (by decide) s (by\n"
            "    rw [⟪3⟫, ← c5x1, ← c5x0]\n    have := c4k 0 (by decide)\n"
            "    rw [show natToF 0 = (0 : F) from rfl, add_zero] at this\n    exact this))", True),
        "verify_gkr_quotient": lambda c: (
            f"Gkr.gkr permute m hones h32 h8 {c[3]} (by decide) (by decide) {given(3)}", True),
        "multilinear_location_prefix": lambda c: (
            f"Piop.location_prefix permute m {c[3]} (by decide) (by decide) {given(3)}", True),
        "mle_of_01234567_etc": lambda c: (
            f"Piop.mle_iota permute m h8 h32 ⟨{c[3]}, by decide, {given(3)[1:-1]}⟩", True),
        "fingerprint_2": lambda c: ("Piop.fingerprint_2 permute m h32", True),
        "mle_of_zeros_then_ones_pow2_log_n_zeros=17": lambda c: (
            "Piop.zeros_pow2_17 permute m h8 h32", True),
        "mle_of_zeros_then_ones": lambda c: (
            f"Piop.zeros permute m h8 h32 {c[4]} (by decide) {given(4)}", True),
        "sumcheck_verify_reversed_degree=11": lambda c: (
            f"Piop.sumcheck_11 permute m hones h32 {c[3]} (by decide) {given(3)}", True),
        "evaluate_air_constraints": lambda c: (
            f"Air.evaluate permute m h32 h8 {c[2]} (by decide) {given(2)}", True),
        "poly_eq_extension_dynamic_ret": lambda c: (
            f"(fun s => Eq.eq_ext permute m {c[4]} (by decide) (by decide) s {given(4)})", True),
        "product_first_n": lambda c: (
            f"(fun s => Eq.product permute m h32 hones {c[3]} (by decide) s {given(3)})", True),
        "dot_product_ee_dynamic": lambda c: (
            "Dot.dot_ee permute m (Or.inr ⟨1, by decide, by decide, by rw [⟪5⟫]; exact hood⟩)",
            True),
        "whir_open": lambda c: (
            f"Open.whir_open permute m hm hones h32 {given(3)} {given(4)}", True),
        "next_mle": lambda c: (
            f"(fun s => NextMle.next_mle permute m hones h32 h8 {c[4]} (by decide) (by decide) s "
            f"{given(4)})", True),
    }
    for k, pc in members(labels, "@function_compute_column_prefixes_n_cols="):
        terms[f"compute_column_prefixes_n_cols={k}"] = lambda c, k=k: (
            f"Piop.columns_{k} permute m h32 {c[3]} (by decide) (by decide) (by decide) "
            f"{given(3)}", True)
    for k, pc in members(labels, "@function_powers_const_n="):
        terms[f"powers_const_n={k}"] = lambda c, k=k: (f"Powers.powers_{k} permute m h32", True)
    for k, pc in members(labels, "@function_fs_receive_chunks_n_chunks="):
        terms[f"fs_receive_chunks_n_chunks={k}"] = lambda c, k=k: (
            f"Receive.receipt_{k} permute m", False)
    for k, pc in members(labels, "@function_fs_sample_chunks_n_chunks="):
        terms[f"fs_sample_chunks_n_chunks={k}"] = lambda c, k=k: (
            f"Sample.sample_{k} permute m h32", False)
    for k, pc in members(labels, "@function_compute_eq_mle_extension_n="):
        terms[f"compute_eq_mle_extension_n={k}"] = lambda c, k=k: (
            f"EqMle.eq_mle_{k} permute m h32", True)
    return terms


def recursion(code, labels, namespace):
    """`recursion` (recursion.py), the terminal node's: the verifier of the proof system, in
    parts."""
    out = header(namespace, "Recursion", "`recursion`: the proof system's verifier, in parts",
                 ["Piop", "Receive", "Sample", "Params", "Commit", "EqMle", "Gkr", "Powers",
                  "Eq", "Air", "Dot", "Open", "NextMle"], ["Guest.Recursion"])
    at = dict(map(tuple, labels))
    if "@function_recursion" not in at:  # (the others verify the masked protocol)
        return out + f"end {namespace}.Recursion\n"
    # (`hood`: the count of answers out of the domain at the commitment, which the first part
    # reads of the parameters)
    hyps = [("hm", "m.size ≤ 2 ^ 26"), ("hones", "Ones m"), ("h32", "ef m 32 = 1"),
            ("h8", "ef m 8 = 0"), ("hood", "cell m (fp + 39) = natToF 1")]
    terms = terms_of(labels)
    names = {pc: n[len("@function_"):] for n, pc in labels if n.startswith("@function_")}
    part, used = 1, []
    opened = "(Open.Spec permute m _ _ _ _ _ _ _ _ (Open.shape_opens permute))"

    def parts(start):
        """The parts of the run from `start` up to its last call: each ends where a call
        returns, some hundred and fifty instructions on. And where the last ends."""
        nonlocal part
        whole, last, text = run(code, start), 0, ""
        for t, (kind, c) in enumerate(whole):
            if kind != "call" or (t - last < 150
                                  and any(kind == "call" for kind, _ in whole[t + 1:])):
                continue
            callees = {}
            for u in range(last, t + 1):
                if whole[u][0] == "call":
                    call = whole[u][1]
                    consts = {f["s1"]: f["res"]["c"] for kind, f in whole[:u]
                              if kind == "fact" and f["op"] == "deref" and f["s0"] == call["frame"]
                              and "c" in f["res"]}
                    callees.setdefault(call["to"], []).append(terms[names[call["to"]]](consts))
            # (what the opening leaves is by its parameters, which are the program's)
            on = " permute m" + (f" {opened}" if at["@function_whir_open"] in callees else "")
            text += seg(code, start, c["ret"], f"part{part}", f"Rec{part}", callees, hyps, on,
                        used=used)
            start, last, part = c["ret"], t + 1, part + 1
        return text, start

    # up to the powers of the opening's combination: a function of their count, by a table
    text, start = parts(at["@function_recursion"])
    out += text
    sizes = sorted(n for n, _ in members(labels, "@function_powers_const_n=") if n & (n - 1) == 0)
    size = lambda k: next(n for n in sizes if n >= k)
    powers = lambda *a: dict(
        name="combination_powers", spec=lambda k, c: f"Powers m {k} ({c[2]}) ({c[3]})",
        hyps=lambda k: [("h32", "ef m 32 = 1")],
        callees={k: (f"(fun s => (Powers.powers_{size(k)} permute m h32 s).imp fun _ => "
                     f"And.imp_right (And.imp_right (powers_le m {k} (by decide))))", True)
                 for k in range(1, 401)})
    join = next(t for kind, t in run(code, start, tables=[powers]) if kind == "table")["join"]
    out += seg(code, start, join, f"part{part}", f"Rec{part}", {}, hyps, tables=[powers],
               used=used)
    part += 1
    text, start = parts(join)  # then to the last call, and to the return
    out += text + seg(code, start, None, f"part{part}", f"Rec{part}", {}, hyps, used=used)
    if PROBE:
        return out + f"end {namespace}.Recursion\n"
    # the parts, one after the other (`hood` is the first's to give)
    steps = "".join(
        f"  obtain ⟨_, l{k}, s, p{k}⟩ := part{k} permute m{''.join(' ' + n for n in ns)} s\n"
        + ("  have hood := Rec1.hood p1\n" if k == 1 else "") for k, ns in enumerate(used, 1))
    binders = "".join(f"({n} : {t}) " for n, t in hyps[:-1])
    out += f"""/-- **`recursion`**: it returns to its caller, having done what its parts do. -/
theorem recursion {{n d : ℕ}} {{fp : F}} {binders}
    (s : After permute program m n d ⟨{at["@function_recursion"]}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Rec.Spec permute m {opened} fp := by
{steps}  exact ⟨_, by omega, s,
    {lines([f"p{k}" for k in range(1, len(used) + 1)], 4, sep=",")}⟩

"""
    return out + f"end {namespace}.Recursion\n"


def masked_turn(degree: int, kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Bind both polynomial evaluations to the same challenge and the correct pad row."""
    if kind == "ret":
        return "", known
    assert kind == "tail" and way == "o" and degree in (3, 11)
    facts, x = zip(*known)
    regs = {c["s1"]: i for i, c in enumerate(facts) if c and c["op"] == "deref" and c["s0"] == 12}
    ext = [i for i, c in enumerate(facts) if c and c["op"] == "ext"]
    assert len(ext) == 4 * degree + 7 and sorted(regs) == list(range(8))
    assert facts[10] is None and facts[18]["size"] == facts[ext[3]]["size"] == degree + 1
    assert facts[-7]["s1"] == 0 and facts[-6]["s1"] == 1

    def horner(start: int) -> str:
        proof = ".zero m"
        for j in range(degree):
            idx = start + 2 * (degree - j - 1)
            dot, add = x[ext[idx]], x[ext[idx + 1]]
            if j == 0:
                add = f"(by simpa only [Nat.mul_zero, natToF_zero, add_zero] using {add})"
            proof = f".succ m {dot} {add}\n        ({proof})"
        return proof

    script = f"""  rw [{x[5]}] at {x[6]}
  rw [{x[9]}, {x[11]}, {x[12]}] at {x[10]}
  rw [{x[17]}] at {x[19]}
  rw [{x[21]}, {x[20]}] at {x[26]}
  rw [{x[20]}] at {x[regs[4]]}
  rw [{x[-8]}] at {x[-5]}
"""
    clean = [c or {"op": "call"} for c in facts]
    # Leave the shared pad base symbolic in both Horner evaluation and mask sum.
    clean[ext[3] - 3] = {"op": "base"}
    for i in ext[4:] + [regs[j] for j in (5, 6, 7)]:
        rewrites = closure(clean, cells(facts[i]))
        if rewrites:
            rules = lines([x[j] for j in rewrites] + ["guest_code"], 4)
            script += f"  simp only [{rules}] at {x[i]}\n"
    loc = ", ".join(reversed(x[27:ext[3] - 2])) + (", " + x[5] if degree == 3 else "")
    script += f"""  have step : MaskedRounds.Trial permute m {degree} (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 5)) (cell m (fp + 6)) (cell m (fp + 2)) := by
    refine MaskedRounds.checked permute m (out := fp + {facts[ext[-2]]['res']['fp']}) H.2.1 H.2.2.1\n      (by decide) {x[6]} {x[7]} {x[8]}
      {x[10]} rfl (by intro i lo hi; interval_cases i; exacts [{', '.join(x[13:17])}])
      {x[18]} {x[19]} ?_ {x[26]} ?_ {x[ext[3]]} {x[ext[4]]} {x[regs[4]]} ?_ ?_ ?_ ?_
    · rw [{x[25]}, {x[24]}, {x[22]}, {x[23]}, add_sub_cancel_right, add_sub_cancel_right]
    · rw [{loc}]; rfl
    · rw [{x[regs[5]]}]
      exact {horner(5)}
    · rw [{x[regs[6]]}, {x[regs[2]]}]
      exact {x[ext[5 + 2 * degree]]}
    · exact {horner(6 + 2 * degree)}
    · rw [{x[regs[7]]}, {x[regs[3]]}]
      exact {x[ext[-1]]}
"""
    return script, [(None, "step"), *known[-7:]]


def masked_header(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Bind the header, duplexes and the full masked quotient to their caller's frame."""
    facts, x = zip(*known)
    assert kind == "fact" and not way and len(facts) >= 105
    assert [i for i, c in enumerate(facts[:97]) if c is None] == [46, 49, 61, 65, 80, 84, 90]
    assert [i for i, c in enumerate(facts[:83]) if c and c["op"] == "poseidon"] == [35, 42, 69, 76]
    assert facts[104] is None
    tags = [", ".join("← " + f for f in x[i:29:2]) for i in (13, 14)]
    script = f"""  have cap := Reader.copied m H.2.2.1 {x[1]} {x[2]} {x[3]} {x[4]}
  rw [{x[0]}] at cap
  have whir : cells m (fp + 32) 8 = LeanVMStatement.Verifier.zkWhirModeObservation := by
    simp only [cells_eight, guest_code, {tags[0]}]
    rfl
  have piop : cells m (fp + 40) 8 = LeanVMStatement.Verifier.zkPiopModeObservation := by
    simp only [cells_eight, guest_code, {tags[1]}]
    rfl
  have modes := Reader.after_modes permute m cap whir piop {x[35]} {x[42]}
  simp only [{x[0]}, {x[34]}, guest_code] at {x[29]} {x[37]}
  have ptr : cell m (fp + 76 + 16) = cell m (fp + 6) := by
    simp only [guest_code, {x[43]}, ← {x[37]}, {x[36]}, ← {x[29]}, {x[12]}]
  have dims := Reader.received permute m modes ptr {x[46]} ({x[44]}.trans {x[41]}) {x[45]}
    {x[49]} ({x[48]}.trans {x[47]}.symm) {x[50]} {x[51]} (by
      rw [cells_eight, {', '.join(x[52:60])}]
      rfl)
  rw [{x[60]}, {x[62]}, {x[63]}] at {x[61]}
  have header : Reader.Header permute m true fp := ⟨dims, {x[61]}⟩
  rw [{x[64]}, {x[66]}, {x[67]}] at {x[65]}
  rw [{x[79]}, {x[75]}, {x[81]}, {x[82]}] at {x[80]}
  have draws : Reader.Draws permute m true fp := by
    refine ⟨⟨{x[65]}, ?_, ?_⟩, _, {x[76]}, ?_, {x[80]}⟩
    · change Pos permute m _ 8 (cell m (fp + 104)) false none true
      rw [{x[68]}]
      exact {x[69]}
    · simp only [Reader.gammaState, ↓reduceIte, {x[68]}, guest_code]
      exact {x[71]}.trans {x[70]}.symm
    · simp only [guest_code]
      exact {x[78]}.trans {x[77]}.symm
  have beyond := {x[104]}.2
  rw [{x[104]}.1.1, {x[103]}] at beyond
"""
    return script, [(None, "header"), (None, "draws"), (None, "H.2.2.2"), (None, "H.2.2.1"),
                    *known[86:97], (None, "H.1"), (None, "beyond")]


def masked_memory(x: tuple[str, ...]) -> str:
    """The first two seals are the multiplicity and the data in the memory fraction."""
    assert len(x) == 149
    return f"""  rw [{x[83]}, {x[85]}] at {x[84]}
  have sel := Reader.Masked.location_at 0 20 (by decide) (by decide)
    {x[97]} {x[98]} {x[99]} {x[100]} {x[101]}
  have idx := Reader.Masked.index_at 20 (by decide) {x[129]} {x[130]} {x[131]} {x[132]} {x[133]}
  have count : cell m (fp + 9561) = 1276 := by rw [{x[122]}, {x[112]}, ← {x[102]}]; rfl
  have globals : Reader.Masked.MemoryBlock m fp := by
    refine ⟨?_, {x[84]}.trans (Reader.eqTable_eval _),
      by rw [← {x[6]}, H.2.2.2], {x[73]}, {x[74]}, {x[129]}, ?_, ?_, count, ?_⟩
    · simp only [Reader.gammaAt, Reader.gammaState, ↓reduceIte, {x[68]}, guest_code]
    · change ef m (cell m (fp + 9554)) = _
      rw [{x[111]}, {x[110]}, ← {x[102]}]; rfl
    · change ef m (cell m (fp + 9560)) = _
      rw [{x[121]}, {x[120]}, {x[112]}, ← {x[102]}]; rfl
    intro w
    have hash := Reader.Masked.memory_eval w idx {x[134]} {x[135]} {x[136]} {x[137]} {x[138]} {x[139]}
    rw [← {x[124]}, H.2.2.2, {x[123]}] at {x[125]}
    rw [← {x[127]}, H.2.2.2, {x[126]}, {x[111]}, {x[110]}, ← {x[102]}] at {x[128]}
    rw [{x[140]}] at {x[141]}
    rw [{x[140]}, ← sub_eq_of_eq_add' {x[141]}] at {x[142]}
    rw [← {x[147]}, H.2.2.2, {x[146]}, {x[144]}, {x[145]}, {x[143]}, {x[121]}, {x[120]},
      {x[112]}, ← {x[102]}] at {x[148]}
    exact Reader.Masked.memory_block w sel hash {x[125]} {x[128]} {x[142]} {x[148]}
"""


def masked_code(x: tuple[str, ...]) -> str:
    """Seventeen GKR and four beta coordinates feed the returned bytecode claim."""
    assert len(x) == 97
    x = ("",) * 149 + x
    coords = lines([*x[167:200], "H.2.2.1", "mul_one"], 8)
    beta = lines([*x[200:207], "H.2.2.1", "mul_one"], 8)
    return f"""  have codeIdx : cell m (fp + 9622) = 8 := by
    apply mul_left_cancel₀ (show (131072 : F) ≠ 0 by decide)
    exact {x[152]}.symm.trans {x[150]}.symm
  have padIdx : cell m (fp + 9628) = 2 := by
    apply mul_right_cancel₀ (show (524288 : F) ≠ 0 by decide)
    rw [← {x[159]}] at {x[160]}
    exact {x[160]}.symm.trans {x[150]}.symm
  have sel := Reader.Masked.location_at (2 ^ 20) 17 (by decide) (by decide)
    (by rw [{x[153]}, codeIdx]; rfl) {x[154]} {x[155]} {x[156]} {x[157]}
  have fill := Reader.Masked.location_at (2 ^ 20) 19 (by decide) (by decide)
    (by rw [{x[161]}, padIdx]; rfl) {x[162]} {x[163]} {x[164]} {x[165]}
  have claim := Reader.Masked.returned {x[151]} {x[166]}
    (by simp only [efs_cons, guest_code, {coords}]; rfl)
    (by simp only [efs_cons, guest_code, {beta}]; rfl)
  have idx := Reader.Masked.index_at 17 (by decide) {x[151]} {x[223]} {x[224]} {x[225]} {x[226]}
  have fillVal := Reader.Masked.code_padding {x[239]} {x[240]} {x[241]} {x[242]} {x[243]}
  have globals : Reader.Masked.CodeBlock m fp := by
    refine ⟨{x[229]}, {x[239]}, {x[151]}, fun h => ?_, fun h => ?_, ?_⟩
    · change ef m (cell m (fp + 9766)) = _
      rw [{x[217]}, {x[216]}, h]; rfl
    · rw [{x[218]}, h]; rfl
    intro w p truth h
    rw [{x[219]}] at {x[220]}
    rw [{x[221]}, {x[217]}, {x[216]}, h] at {x[222]}
    rw [{x[234]}, {x[233]}, {x[228]}, {x[232]}, {x[227]}, {x[230]}, ← {x[231]}, idx] at {x[236]}
    rw [{x[238]}, {x[237]}, {x[235]}, ← sub_eq_of_eq_add' {x[236]}, {x[244]}, fillVal] at {x[245]}
    exact Reader.Masked.code_block w p truth claim sel fill {x[220]} {x[222]} {x[245]}
"""


LookupFacts = tuple[dict | None, ...]
LookupHead = tuple[str, int, int, int]
LAST_SEALED_SLOT = 15524


def lookup_cuts(whole: list[tuple[str, dict]]) -> set[int]:
    """Finish each block between lookup updates, keeping each pair of dot products intact."""
    def end(loc: dict[str, int]) -> int:
        i, = [i for i, (kind, c) in enumerate(whole) if kind == "fact" and c["res"] == loc]
        return i

    dots = [i for i, (kind, c) in enumerate(whole) if kind == "fact" and
            c.get("kind") == "dot" and c["size"] > 1 and c["b"] == m_(9539)]
    assert len(dots) == 2 * (4 + 15 + 32)
    # Header, bytecode, and the two precompile reads at the start of each table.
    cuts = {end(m_(9617)), end({"fp": 9838}), *(end(m_(i)) for i in (9852, 9853, 9854))}
    # Keep the final lookup with the writes which consume its totals.
    for n in [1, 4, *range(7, 20, 3), *range(23, 51, 4)]:
        cuts.add(dots[2 * n - 1] + 2)
    cuts.add(end(m_(15624)) + 1)
    return cuts


def lookup_row(facts: LookupFacts, x: tuple[str, ...], start: int, div: int, dot: int,
               last: int, h: int, k: int) -> tuple[str, str, str, str, str]:
    """One lookup has two dot products over the same columns, with an optional address bias."""
    size = facts[dot]["size"]
    indexed = facts[div - 2 * size - 1]["op"] == "ext"
    copies = div - 2 * size
    shift = facts[copies - 2]["res"]["c"] if indexed else 0
    keys = [facts[i]["a"]["m"] for i in range(copies, div, 2)]
    if indexed:
        keys[0] = facts[copies - 1]["b"]["m"]
    desc = f"({facts[dot + 2]['res']['c']}, {shift}, {keys})"
    before = (f"Reader.Masked.partialAt m fp {facts[start]['c']['m']}"
              f" (Reader.fieldAt m fp {facts[dot - 1]['a']['m']})"
              f" {facts[last - 4]['a']['fp']} {facts[last]['res']['fp']}")
    ptr = facts[dot - 2]["res"]["m"] if facts[dot - 2]["op"] == "add" else None
    if ptr:
        num = f"(Reader.fieldAt m fp {ptr})"
        nc = f"((congrArg (ef m) {x[dot-2]}).trans {x[dot-1]})"
    else:
        num = f"(ef m (fp + {facts[dot-1]['res']['fp']}))"
        nc = x[dot - 1]
    after = (f"Reader.Masked.partialAt m fp {facts[start]['res']['m']} {num}"
             f" {facts[last-4]['res']['fp']} {facts[last]['b']['fp']}")
    row = f"row{k}"
    buf = copies - (6 if indexed else 2)
    const = list(x[copies:div:2])
    if indexed:
        const += [x[copies-4], x[copies-3], "← " + x[copies-2], x[copies-1], "Reader.Masked.indexed"]
    else:
        const.append("Reader.Masked.Rows.direct")
    masks = lines([*x[copies+1:div:2], "Reader.Masked.masks"], 10)
    c, w = [facts[b]["a"]["c"] for b in (buf, buf + 1)]
    script = f"""  rw [{x[dot+4]}, dotSum_of m (by decide) {x[dot]}, {x[buf]}, {x[dot+3]},
    {x[dot+1]}, ← {x[dot+2]}] at {x[dot+6]}
  rw [{x[dot+7]}, {x[dot+5]}, ← sub_eq_of_eq_add' {x[dot+6]}] at {x[last-4]}
  rw [{x[last-1]}, {x[last-3]}, dotSum_of m (by decide) {x[last-2]}, {x[buf+1]}] at {x[last]}
  have {row} := Reader.Masked.Rows.one m fp {h} {k}
    ({before})
    ({after})
    {desc} (u := fp + {c}) (z := fp + {w}) (frame := cell m (fp + {facts[div+1]['s0']}))
    (by decide) (by decide) (by decide) {x[start]}
    (by rw [{x[div+1]}]; exact {x[div]}) {x[div+2]} {x[div+3]} {x[div+4]} {x[div+5]}
    {nc} {x[last-4]} {x[last]}
    (by intro one; change efs m _ {size} = _; simp only [efs_cons, guest_code, one, mul_one, {lines(const, 10)}]; rfl)
    (by intro one; change efs m _ {size} = _; simp only [efs_cons, guest_code, one, mul_one, {masks}]; rfl)
"""
    return script, row, before, after, desc


def lookup_batch(indices: list[int], facts: LookupFacts, x: tuple[str, ...], calls: list[int],
                 block: tuple[int, int], params: list[tuple[str, int]]) -> tuple[str, InstructionFacts]:
    """Construct the directory and accumulator proofs from the instructions in a straight-line block."""
    keys = [facts[i+6]["res"]["m"] for i in calls]
    start = facts[calls[0]+7]["c"]["m"]
    final = calls[-1]
    if indices[-1] == LAST_SEALED_SLOT:  # No increment after the last use.
        stop = f"cell m (fp + {facts[final+7]['c']['m']}) + 1"
    else:
        stop = f"cell m (fp + {facts[final+9]['res']['m']})"
    script = f"""  have assigned : Reader.Masked.Assigned m fp (cell m (fp + {start})) ({stop})
      {indices} {keys} := by
"""
    for i, slot, key in zip(calls, indices, keys):
        script += (f"    refine Reader.Masked.Assigned.cons (key := {key}) (slot := {slot})"
                   f" {x[i+6]} ({x[i+8]}.trans (congrArg (cell m (fp + 123) + ·) {x[i+7]})) ?_\n")
        if slot != LAST_SEALED_SLOT:
            script += f"    rw [← {x[i+9]}]\n"
    script += "    exact .nil\n"
    dots = [i for i, f in enumerate(facts) if f and f.get("kind") == "dot" and
            f["size"] > 1 and f["b"] == m_(9539)]
    h, k = block
    rows, specs, first = [], [], 0
    for a, b in zip(dots[::2], dots[1::2]):
        div, = [i for i in range(first, a) if facts[i] and facts[i]["op"] == "mul"
                and facts[i]["a"] == {"c": 2**h}]
        more, row, before, after, desc = lookup_row(facts, x, first, div, a, b+2, h, k+len(rows))
        if not rows:
            initial = before
        script += more
        rows.append(row)
        specs.append(desc)
        first = b + 3
    assert rows and first + (14 if indices[-1] == LAST_SEALED_SLOT else 0) == len(x)
    params.append((f""" {keys}
        (fun fp => cell m (fp + {start})) (fun fp => {stop}) {h} {k}
        (fun fp => {initial})
        (fun fp => {after})
        [{', '.join(specs)}]""", len(rows)))
    proof = rows[0]
    for row in rows[1:]:
        script += f"  have accu{row} := Reader.Masked.Rows.append {proof} {row}\n"
        proof = f"accu{row}"
    return script, [(None, "assigned"), (None, proof)]


# Segment number mapped to table, height, first block and first pad.
HEADERS: dict[int, LookupHead] = {
    3: ("execution", 19, 3, 1277),
    6: ("extension", 18, 16, 1298),
    12: ("permutation", 15, 256, 1318),
}


def lookup_head(header: LookupHead, facts: LookupFacts,
                names: tuple[str, ...]) -> tuple[str, InstructionFacts]:
    """The selector, both padded values, and the four directory entries of a precompile."""
    table, h, k, count = header
    assert len(facts) == (41 if table == "execution" else 42)
    f, x = facts[-39:], names[-39:]
    sec = f"Reader.Masked.{table} m fp"
    pos, arg = f[0]["res"]["m"], f[1]["s0"]
    first, last = f[13]["c"]["m"], f[30]["res"]["m"]
    prev = " ".join(f"(ef m (fp + {f[j]['a']['fp']}))" for j in (18, 20, 32, 34))
    ptr = f"{names[1]}.trans fromCode" if table == "execution" else f"{names[2]}.trans {names[1]}"
    script = f"""  have sel := Reader.Masked.block_index (fp := fp) (m := m) {h} {k}
    (frame := cell m (fp + {arg})) (u := cell m (fp + {pos})) (by decide) (by decide)
    (by rw [← {names[0]}]; rfl) (by rw [{x[1]}]; exact {x[0]}) {x[2]} {x[3]} {x[4]} {x[5]}
  have headSpec : Reader.Masked.Head m fp ({sec}) := by
    refine ⟨?_, fun fromCode beginAt => ?_⟩
    · change cell m (fp + {pos}) = natToF ({k} * 2 ^ {h})
      rw [← {names[0]}]; rfl
    change cell m (fp + {first}) = {count} at beginAt
    have count := {x[30]}
    rw [{x[15]}, beginAt] at count
    have nw := {x[36]}
    have dw := {x[38]}
    rw [{x[14]}, {x[13]}, beginAt] at nw
    rw [{x[29]}, {x[28]}, {x[15]}, beginAt] at dw
    refine ⟨count, ⟨{x[35]}, nw, {x[37]}, dw, {ptr}⟩, ?_⟩
    have nc := (congrArg (ef m) {x[17]}).trans {x[18]}
    rw [{x[16]}] at nc
    rw [{x[19]}, {x[14]}, {x[13]}, beginAt] at {x[20]}
    rw [{x[31]}] at {x[32]}
    rw [{x[33]}, {x[29]}, {x[28]}, {x[15]}, beginAt] at {x[34]}
    exact Reader.Masked.accumulate ({sec})
      {prev}
      _ (fun _ => rfl) sel nc {x[20]} {x[32]} {x[34]}
"""
    return script, [(None, "headSpec")]


def last_comparisons(x: tuple[str, ...], before: LookupFacts) -> str:
    """Close the row total and derive both comparisons from their actual four writes."""
    a = x[-14:]
    pointer, = [i for i, f in enumerate(before) if f and f["res"] == m_(15592)]
    return f"""  have fill := Reader.Masked.layout_value {a[0]} {a[1]} {a[2]} {a[3]}
  rw [{a[4]}] at fill
  rw [{x[pointer]}, fill] at {a[5]}
  rw [{a[6]}] at {a[7]}
  rw [{a[8]}] at {a[9]}
  rw [{a[10]}] at {a[11]}
  rw [{a[12]}] at {a[13]}
  have writes : Reader.Masked.Writes m fp := ⟨{a[5]}, {a[7]}, {a[9]}, {a[11]}, {a[13]}⟩
"""


def join_batches() -> str:
    """Form exactly the three host tables. The type fixes the keys using the host read schedule."""
    code = ""
    for start, stop, label in [(3, 6, "Exec"), (6, 12, "Ext"), (12, 21, "Perm")]:
        a, b = f"a{start+1}", f"b{start+1}"
        for i in range(start+2, stop):
            code += (f"  have assigned{i} := Reader.Masked.Assigned.append {a} a{i}\n"
                     f"  have got{i} := Reader.Masked.Rows.append {b} b{i}\n")
            a, b = f"assigned{i}", f"got{i}"
        key = {"Exec": "execution", "Ext": "extension", "Perm": "poseidon"}[label]
        code += f"""  have {label.lower()}Data : Reader.Masked.{label}Data m fp := by
    unfold Reader.Masked.{label}Data Reader.Masked.TableData
    rw [Reader.{key}_keys]
    exact ⟨p{start}, {a}, {b}⟩
"""
    return code


def sealed_part(indices: list[int], initial: bool, header_at: LookupHead | None,
                block: tuple[int, int] | None, params: list[tuple[str, int]], kind: str,
                known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Trace each sealed extension field read and the zero padding required by the reader."""
    facts, x = zip(*known)
    script, result = "", []
    if initial:
        script, header = masked_header(kind, known, way)
        link = "⟨" + ", ".join(n for _, n in header[2:]) + "⟩"
        result = header[:2] + [(None, link)]
    calls = [i for i in range(104 if initial else 1, len(facts) - 5)
             if facts[i] is None and facts[i + 3] and facts[i + 3].get("s1") == 5]
    assert indices == [facts[i + 2]["res"]["m"] for i in calls]
    for i in calls:
        script += f"  rw [{x[i-1]}, {x[i+1]}, {x[i+2]}] at {x[i]}\n"
    tail = "MaskedInput.Reads.nil"
    for i in reversed(calls):
        tail = f"(MaskedInput.Reads.cons {x[i]} {x[i+3]} {x[i+4]} {x[i+5]}\n      {tail})"
    result.append((None, tail))
    if initial or indices == [9764]:
        script += masked_memory(x) if initial else masked_code(x)
        result.append((None, "globals"))
    elif header_at:
        more, fields = lookup_head(header_at, facts, x)
        script += more
        result.extend(fields)
    elif block:
        more, fields = lookup_batch(indices, facts, x, calls, block, params)
        script += more
        result.extend(fields)
        if indices[-1] == LAST_SEALED_SLOT:
            script += last_comparisons(x, facts)
            packed = "⟨" + ", ".join(n for _, n in result) + "⟩"
            result = [(None, packed), (None, "writes")]
    return script, result


def sealed_parts(code: list[dict], pc: int, lean: str, whole: list[tuple[str, dict]],
                 parts: list[tuple[int, int, list[int]]], callees: dict,
                 held: list[tuple[str, str]]) -> str:
    """Concatenate the blocks up to the last sealed lookup. The instantiation fixes all 82 slots."""
    out, steps, chunks = "", "", []
    assert len(parts) == 20
    for j, (start, stop, reads) in enumerate(parts, 1):
        assert reads
        src = whole[reads[0] - 1][1]["res"]["m"]
        dst = whole[reads[-1] + 1][1]["res"]["m"]
        indices = [whole[i + 2][1]["res"]["m"] for i in reads]
        spec = {1: "Reader.Masked.StartMemory", 2: "Reader.Masked.StartCode"}.get(j, "MaskedInput")
        on = f" permute m {src} {dst} {indices}"
        header_at = HEADERS.get(j)
        if header_at:
            table, height, index, _ = header_at
            spec, on = "Reader.Masked.Precompile", on + f" Reader.Masked.{table}"
        block = (height, index) if j > 3 and not header_at else None
        used, params = [], []
        if block:
            spec = "Reader.Masked.LastBatch" if indices[-1] == LAST_SEALED_SLOT else "Reader.Masked.Batch"
            on += "DETAILS"
        text = seg(code, start, stop, f"{lean}_read_{j}", spec, callees, held, on, used=used,
                   bundle=lambda *args: sealed_part(indices, j == 1, header_at, block, params, *args))
        if block:
            (arguments, count), = params
            index += count
            text = text.replace("DETAILS", arguments)
        out += text
        chunk = f"r{j}"
        chunks.append(chunk)
        pattern = {1: f"header, draws, link, {chunk}, mem", 2: f"{chunk}, code"}.get(j, chunk)
        if header_at:
            pattern = f"{chunk}, p{j}"
        if block:
            pattern = f"{chunk}, a{j}, b{j}"
            if indices[-1] == LAST_SEALED_SLOT:
                pattern = f"⟨{pattern}⟩, writes"
        steps += (f"  obtain ⟨_, l{j}, s, {pattern}⟩ := {lean}_read_{j} permute m"
                  f"{' H' if used[0] else ''} s\n")
    proof = chunks.pop()
    for chunk in reversed(chunks):
        proof = f"(MaskedInput.Reads.append {chunk}\n      {proof})"
    return out + f"""theorem {lean}_1 {{n d : ℕ}} {{fp : F}} (H : {held[0][1]})
    (s : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨{parts[-1][1]}, fp⟩ ∧
      Reader.Masked.Checked permute m fp := by
{steps}{join_batches()}  exact ⟨_, by omega, s, ⟨header, draws, link,
    {proof}⟩, ⟨mem, code, execData, extData, permData⟩, writes⟩

"""


def masked_top(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Fold the 32 pairs on the top line before checking the relation at slot 38."""
    assert kind == "fact" and not way
    facts, x = zip(*known)
    assert len(x) == 226 and [i for i, f in enumerate(facts) if f is None] == [1, 6, 197, 211, 215]
    script = f"""  rw [{x[0]}, {x[2]}, {x[3]}] at {x[1]}
  rw [{x[5]}, {x[7]}, {x[8]}] at {x[6]}
"""
    a, b = "(cell m (fp + 18))", "(cell m (fp + 19))"
    for n, start, stop in [(16, 10, 136), (8, 136, 168), (4, 168, 184), (2, 184, 192), (1, 192, 196)]:
        arithmetic = [i for i in range(start, stop) if facts[i]["op"] == "ext"]
        assert len(arithmetic) == 4 * n
        c, d = [f"(fp + {facts[i]['res']['fp']})" for i in arithmetic[2:4]]
        den = set(arithmetic[3::4])
        nums = lines([x[i] for i in range(start, stop) if i not in den], 6)
        dens = lines([x[i] for i in range(start, stop) if i in den
                      or facts[i].get("c") == {"m": 19}], 6)
        script += f"""  have fold{n} := MaskedTop.fold m {n} {a} {b} {c} {d}
    (by simp only [Nat.reduceMul, efs_cons, upNum, guest_code, {nums}]; rfl)
    (by simp only [Nat.reduceMul, efs_cons, upDen, guest_code, {dens}]; rfl)
"""
        a, b = c, d
    script += f"""  rw [{x[196]}, {x[198]}] at {x[197]}
  rw [{x[210]}, {x[212]}, {x[213]}] at {x[211]}
  rw [{x[214]}, {x[216]}] at {x[215]}
  have c := {x[203]}
  rw [{x[200]}, dotSum_of m (by decide) {x[201]}, {x[199]}, {x[202]}] at c
  have w := {x[209]}
  rw [← {x[208]}, H.2.2.2, {x[205]}, dotSum_of m (by decide) {x[206]}, {x[204]},
    {x[199]}, {x[207]}] at w
  have den := dotSum_of m (by decide) {x[218]}
  rw [{x[9]}] at den
  have nw := {x[221]}
  rw [{x[219]}, dotSum_of m (by decide) {x[220]}] at nw
  have dw := {x[225]}
  rw [{x[223]}, dotSum_of m (by decide) {x[224]}, {x[222]}] at dw
"""
    num = f"""(by rw [MaskedTop.split, ← {x[9]}, fold16, fold8, fold4, fold2, fold1, MaskedTop.single]; exact c)"""
    return script, [(None, f"⟨{x[4]}, {x[1]}, {x[6]}⟩"),
                    *[(None, t) for t in ("_", "_", x[197], num, "w", x[211], x[215],
                                          f"dotSum_of m (by decide) {x[217]}", "den", "nw", "dw")]]


def masked_layer(k: int, on: str, kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Bind each inlined line to the preceding sumcheck, its pad interval and its two relations."""
    facts, names = zip(*known)
    assert not way and kind == ("ret" if k == 23 else "fact")
    # The first layer uses the two bare base pointers, the last writes the four results out.
    x = list(names)
    if k == 5:
        x[12:12] = ["", ""]
        zero = "show natToF (5 * (2 * (5 - 5))) = 0 from rfl"
        rel = [f"rw [{x[21 + i]}, MaskedLayer.atPad, {zero}, add_zero]" for i in (0, 1)]
    else:
        rel = [f"rw [{x[21 + i]}, {x[12 + i]}]; rfl" for i in (0, 1)]
    outputs = [""] * 4
    if k == 23:
        for i, j in reversed(list(enumerate([76, 78, 83, 88]))):
            name = x.pop(j)
            outputs[i] = f"rw [{name}]; " if i < 2 else f"{name}, "
    assert len(x) == 87 and [i for i, v in enumerate(x) if v.endswith("k")] == [23, 28, 39, 57, 74]
    f = facts[12 if k == 5 else 14]["s0"]
    sub = facts[59 if k == 5 else 61]["b"]["fp"]
    point = f"(fp + {facts[10]['a']['c']})"
    # The first equality precompile reads through a pointer, the others read the frame.
    at_point = f"  rw [{x[10]}] at {x[64]}\n" if k == 5 else ""
    last = f"{x[10]}, " if k == 23 else ""
    script = f"""  rw [{x[27]}, ← {x[24]}, {x[29]}, {x[30]}] at {x[28]}
  rw [{x[38]}, {x[40]}, {x[41]}] at {x[39]}
  rw [{x[56]}, {x[37]}, {x[58]}] at {x[57]}
  rw [{x[73]}, {x[46]}, {x[75]}] at {x[74]}
{at_point}  have eq := eqProd_of m (by decide) {x[64]}
  have lc := dotSum_of m (by decide) {x[60]}
  have lw := dotSum_of m (by decide) {x[63]}
  have nw := dotSum_of m (by decide) {x[80]}
  have dw := dotSum_of m (by decide) {x[84]}
  have layer : MaskedLayer.Post{on} fp := by
    dsimp only [MaskedLayer.Post]\n    refine ⟨_, cell m (fp + {f}), _, _, _, _, _, ef m (fp + {sub}), {x[1]}, ?_, {x[23]}, {x[14]}.trans {x[0]},
      {x[15]}, ?_, ?_, {x[18]}, ?_, ?_, ?_, ?_, {x[28]}, ?_, {x[39]}, ?_, {x[57]}, ?_,
      ?_, ?_, {x[74]}, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [guest_code]; exact {x[3]}.trans {x[2]}.symm
    · rw [{x[16]}, {x[5]}, {x[6]}, {x[4]}]; simp only [guest_code]
    · rw [{x[17]}, {x[8]}, {x[9]}, {x[7]}]; simp only [guest_code]
    · rw [{x[19]}, {x[11]}]; rfl
    · rw [{x[20]}]{"" if k == 23 else "; exact " + x[10]}
    · {rel[0]}
    · {rel[1]}
    · intro i lo hi; interval_cases i; exacts [{', '.join(x[31:37])}]
    · intro i lo hi; interval_cases i; exacts [{', '.join(x[42:46])}]
    · have line := {x[61]}
      rw [{x[55]}, {x[53]}, {x[51]}, {x[52]}, {x[54]}, {x[50]}, {x[47]}, {x[48]}, {x[49]},
        lc, {x[59]}] at line
      simpa only [MaskedLayer.check, guest_code] using line
    · have c := {x[68]}
      rw [{x[65]}, {x[66]}, eq, {x[67]}] at c
      rw [{x[25]}{", " + x[10] if k == 23 else ""}]
      exact c
    · have w := {x[72]}
      rw [{x[69]}, {x[70]}, eq, lw, {x[62]}, {x[59]}, {x[71]}] at w
      rw [{x[26]}{", " + x[10] if k == 23 else ""}]
      exact w
    · {outputs[0]}exact dotSum_of m (by decide) {x[76]}
    · have den := dotSum_of m (by decide) {x[77]}
      rw [{x[47]}] at den
      {outputs[1]}exact den
    · rw [{outputs[2]}{x[81]}, {x[37]}, {x[79]}, nw, {x[78]}]; rfl
    · rw [{outputs[3]}{x[85]}, {x[37]}, {x[83]}, dw, {x[82]}]; rfl
    · rw [{last}show {point} + natToF (5 * {k}) = fp + {facts[-1]["res"]["fp"]} from (by
        change {point} + {5 * k} = fp + {facts[-1]["res"]["fp"]}
        simp only [guest_code]), {x[86]}, {x[46]}, H.2.2.1, mul_one]
"""
    return script, [(None, "layer")]


def masked_quotient(code, pc, lean, where, whole, callees, held):
    """Split at the 19 duplexes that draw the layer challenges."""
    offsets = [i - 1 for i, (kind, c) in enumerate(whole) if kind == "fact" and c["op"] == "poseidon"]
    assert len(offsets) == 19
    cuts = [where[id(whole[i][1])] for i in offsets]

    def row(start):
        ops = [c for kind, c in whole[start:start + 10]]
        fs = ops[1]["a"]["m"]
        values = [ops[i][key]["fp"] for i, key in [(6, "a"), (9, "a"), (4, "b"), (7, "b")]]
        point, = [c["a"] for kind, c in whole[start:start + 90]
                  if kind == "fact" and c["op"] == "ext" and c["kind"] == "eq"]
        pt = f"fp + {point['fp']}" if "fp" in point else f"cell m (fp + {point['m']})"
        return f"⟨cell m (fp + {fs}), {pt}, " + ", ".join(f"ef m (fp + {v})" for v in values) + "⟩"

    rows = [row(i) for i in offsets] + [
        "⟨cell m (fp + 6), cell m (fp + 7), " + ", ".join(
            f"ef m (cell m (fp + {i}))" for i in range(8, 12)) + "⟩"]
    out = seg(code, pc, cuts[0], f"{lean}_top", "MaskedTop", callees, held,
              f" permute m {rows[0]}", bundle=masked_top)
    steps = f"  obtain ⟨_, ltop, s, head⟩ := {lean}_top permute m H s\n"
    for k, (a, b, x, y) in enumerate(zip(cuts, cuts[1:] + [None], rows, rows[1:]), 5):
        on = f" permute m {k}\n      {x}\n      {y}"
        out += seg(code, a, b, f"{lean}_{k}", "MaskedLayer", callees, held, on,
                   bundle=lambda *args: masked_layer(k, on, *args))
        steps += f"  obtain ⟨_, l{k}, s, p{k}⟩ := {lean}_{k} permute m H s\n"
    return out + f"""theorem {lean} {{n d : ℕ}} {{fp : F}} (H : {held[0][1]})
    (s : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧
      MaskedTop.Quotient permute m fp := by
{steps}  exact ⟨_, by omega, s, _, head, {', '.join(f'_, p{k}' for k in range(5,24))}, rfl⟩

"""


def masked_products(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Each sparse column writes both sums and advances one power. The first execution
    column also advances past the final program counter."""
    assert kind == "fact" and not way
    shift = 1 if len(known) == 95 else 0
    assert len(known) in (95, 89, 179)
    names = [x for _, x in known[shift:]] + ["rfl"]
    rest = ".nil"
    for i in reversed(range(0, len(names), 5)):
        rest = f"(.step {' '.join(names[i:i + 5])}\n      {rest})"
    return "", known[:shift] + [(None, rest)]


def masked_selectors(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """A sparse selector uses the initial power cursor again. Only the first execution
    selector uses the base pointer itself instead of a computed offset."""
    assert not way
    count, stop = {89: (19, 69), 87: (18, 67), 136: (36, 121)}[len(known)]
    block = [x for _, x in known[11:stop]]
    if count == 19:
        block.insert(0, "(by rw [Nat.mul_zero, natToF_zero, add_zero])")
    ptr = block.pop(1)
    block[2] = f"(by rw [{ptr}] at {block[2]}; exact {block[2]})"
    block.pop(-2)
    assert len(block) == 3 * count
    rest = ".nil"
    for i in reversed(range(0, len(block), 3)):
        rest = f"(.step {' '.join(block[i:i + 3])}\n      {rest})"
    return "", known[:11] + [(None, rest), known[stop - 2]] + known[stop:]


def pad_columns(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Read the unrolled 32 columns of each row. The first has no column offset."""
    if kind == "ret":
        return "", known
    assert kind == "tail" and len(known) == 176
    rest = "PadRows.Columns.last"
    for i in reversed(range(13, 168, 5)):
        step = " ".join(x for _, x in known[i:i + 5])
        rest = f"(PadRows.Columns.step {step}\n      {rest})"
    args = " ".join(x for _, x in known[10:13])
    cols = f"(PadRows.Columns.first {args}\n      {rest})"
    return "", known[5:10] + [(None, cols)] + known[168:]


def fixed_turn(term: str, kind: str, known: InstructionFacts, way: str,
               arity: int = 3) -> tuple[str, InstructionFacts]:
    """Separate the counter test and tail call from the facts used for the current row."""
    if kind == "ret":
        return "", known
    assert kind == "tail" and way == "o"
    split = len(known) - (arity + 4)
    body = lines([x for _, x in known[5:split]], 8, sep="")
    args = ", ".join(x for _, x in known[-arity:])
    copied = f"(by funext j; fin_cases j; exacts [{args}])"
    return "", [(None, f"({term}\n        {body})"), *known[split:-arity], (None, copied)]


def salted_switch(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Resolve the singleton sampling table and keep the same leaf array at the two calls."""
    assert kind == "ret" and not way and len(known) == 83
    facts, x = zip(*known)
    n = facts[56]["res"]["c"]
    assert facts[77]["size"] == n
    script = f"""  rw [{x[0]}, {x[2]}, {x[3]}] at {x[1]}
  rw [{x[4]}, {x[6]}, {x[7]}] at {x[5]}
  rw [{x[8]}, {x[10]}, {x[11]}] at {x[9]}
  rw [{x[15]}, {x[18]}] at {x[17]}
  rw [show {x[49]} = {(n + 7) // 8} by omega] at {x[53]}
  rw [MerkleBatch.Spec, {", ".join(x[56:61])}] at {x[61]}
  rw [SaltedFold.Spec, {x[62]}, {x[63]}, {x[65]}] at {x[64]}
  rw [← {x[66]}] at {x[67]}
  rw [{x[71]}, {x[70]}, {x[73]}] at {x[72]}
"""
    fields = [x[j] for j in (1, 5, 9, 12, 13, 14, 17, 53, 67)]
    fields += [f"SaltedSwitch.cursor m {x[66]} {x[68]} {x[69]}", x[82], "_", "_", "_",
               "by decide +kernel", x[61], x[64], x[72], x[74],
               f"SaltedSwitch.target m (n := {n}) (by decide) " + " ".join(x[75:82])]
    return script, [(None, field) for field in fields]


def salted_batch(part: int, kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Associate the sampled epsilon and the whole copied folding point with their sumcheck."""
    assert not way and 1 <= part <= 6
    facts, x = zip(*known)
    if part == 1:
        assert len(x) == 8
        return f"  rw [{x[3]}, {x[5]}, {x[6]}, ← {x[7]}] at {x[4]}\n", known[:3] + [known[4]]
    width = facts[14]["res"]["c"]
    first = 22 if part == 2 else 23
    stop = first + 2 * width - 1
    assert len(x) == stop + (0 if part == 6 else 17)
    script = f"""  rw [{x[0]}, {x[2]}, {x[3]}] at {x[1]}
  rw [{x[9]}, {x[10]}, ← {x[8]}] at {x[12]}
  rw [← {x[11]}] at {x[12]}
  rw [GroundSumcheck.Spec, {x[13]}, {x[14]}, {x[15]}, {x[18]}, {x[19]}, {x[20]}, ← {x[21]}] at {x[17]}
  rw [← {x[21]}] at {x[first]} {" ".join(x[first + 1:stop:2])}
"""
    # The first copy uses its source without a pointer addition.
    copies = [f"SaltedBatches.firstCopy m H.2.2.1 {x[first]}"]
    for j in range(first + 1, stop, 2):
        copies.append(f"SaltedBatches.copy m H.2.2.1 {x[j]} {x[j + 1]}")
    copied = (f"by\n      intro j hj\n      change j < {width} at hj\n      interval_cases j\n" +
              "\n".join(f"      · exact {p}" for p in copies))
    point = "(fun h => False.elim (h rfl))" if part == 2 else f"(fun _ => {x[22]})"
    batch = ["_", "_", "_", x[1], x[4], x[5], x[6], f"({x[8]}.trans {x[7]})", x[12], x[17], point, copied]
    if part < 6:
        tail = x[stop:]
        script += f"  rw [← {x[21]}] at {tail[3]}\n"
        for dest, src in zip(tail[7:12], tail[12:]):
            script += f"  rw [← {src}] at {dest}\n"
        batch = ["_", "⟨" + ", ".join(batch) + "⟩", tail[4], *tail[:4], *tail[5:12]]
    return script, [(None, x) for x in batch]


def spot_checks(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Authenticate the five mask trees and the blind tree before checking their combination."""
    facts, x = zip(*known)
    assert kind == "ret" and not way and len(x) == 269
    script = f"""  rw [← {x[0]}] at {x[1]}
  rw [{x[5]}, {x[4]}, {x[7]}] at {x[6]}
  rw [← {x[8]}] at {x[9]}
  rw [show {x[42]} = 5 by omega] at {x[46]}
"""
    trees = []
    for j in range(56, 97, 10):
        args = ", ".join(x[j - 5:j])
        script += f"  rw [MerkleBatch.Spec, {args}, ← {x[j - 6]}, ← {x[j + 1]}] at {x[j]}\n"
        trees.append(x[j])
    script += f"""  rw [MerkleBatch.Spec, {", ".join(x[100:105])}] at {x[105]}
  have acc0 := SpotChecks.first m (cell m (fp + 5)) _ {x[6]}
"""
    calls = [j for j in range(110, 260) if facts[j] is None]
    assert len(calls) == 21
    for idx, j in enumerate(calls, 1):
        group, row = (0, idx) if idx < 6 else (1 + (idx - 6) // 4, (idx - 6) % 4)
        if row == 0 or idx == 1:
            directory = x[j - 6]
        args = [*x[j - 3:j], x[j + 1], x[j - 4], f"← {x[j - 5]}", f"← {directory}"]
        if idx == 1:
            args.extend([f"← {x[107]}", f"← {x[106]}"])
        script += f"""  simp only [SpotRow.Add.Post, {", ".join(args)}] at {x[j]}
  have acc{idx} := SpotChecks.next m _ _ {group} {row} acc{idx - 1}
    (dst := cell m (fp + {facts[j + 1]["res"]["m"]})) (by
      simpa only [SpotChecks.source, show SpotChecks.offset {group} =
        {0 if group == 0 else 2 + 5 * group} from rfl, Nat.reduceAdd, Nat.reduceMul, guest_code, add_zero] using {x[j]})
"""
    batch = (f"by\n      intro i hi\n      interval_cases i <;> simp only [SaltedBatches.slot, "
             f"guest_code, {x[47]}, add_zero]\n      exacts [{', '.join(trees)}]")
    fields = [x[1], f"SaltedSwitch.cursor m {x[0]} {x[2]} {x[3]}", x[6], x[9],
              f"SaltedSwitch.cursor m {x[8]} {x[10]} {x[11]}", x[46], batch, x[105], "acc21",
              "SpotChecks.visited m " + " ".join(x[260:])]
    return script, [(None, field) for field in fields]


def spot_add(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """All 41 coefficients, including the blinding part, use the same scalar."""
    facts, x = zip(*known)
    assert kind == "ret" and not way and len(facts) == 204
    script = f"""  have add : SpotRow.Add.Post m fp := by
    intro pt
    apply SpotRow.add
    simp only [{x[0]}]
    intro i hi
    interval_cases i <;> simp only [Nat.reduceMul, guest_code, add_zero]
"""
    for i in range(41):
        end = 3 + i * 5
        terms = ", ".join(x[1 if i == 0 else end - 4:end])
        script += f"    · simpa only [{terms}] using {x[end]}\n"
    return script, [(None, "add")]


def spot_turn(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Bind the five polynomial lengths and the six row products to one sampled point."""
    if kind == "ret":
        return "", known
    facts, x = zip(*known)
    assert len(x) == 278 and way == "o"
    script = f"""  have hp : BasePowers m (cell m (fp + 215)) (cell m (fp + 14)) 199 := by
    rw [{x[5]}]
    refine ⟨{x[6]}.symm, ?_⟩
    intro j hj
    have lt : j < 198 := by omega
    interval_cases j <;> simp only [guest_code, Nat.reduceAdd, add_zero]
    exacts [{", ".join(x[9:207])}]
"""
    for j in (207, 210, 216, 222, 228):
        script += (f"  have e{j} := SpotRow.eval m (n := {facts[j]['size']}) "
                   f"(by decide) (by decide) hp {x[j]}\n")
    for j in (237, 242, 247, 252, 257, 262):
        script += (f"  have e{j} := SpotRow.dot_row m (n := {facts[j]['size']}) "
                   f"(by decide) {x[j]}\n")
    lhs = [x[7], f"← {x[8]}", "e207"]
    for j in (210, 216, 222, 228):
        lhs.extend([x[j - 2], f"← {x[j - 1]}", f"e{j}", x[j + 1], x[j + 2], x[j + 3]])
    rhs = [f"← {x[232]}", x[234], x[258], x[259], x[260], f"← {x[261]}", "e262", *x[263:266]]
    for j in (237, 242, 247, 252, 257):
        rhs.extend([x[j - 2], f"← {x[j - 1]}", f"e{j}"])
        if j < 257:
            rhs.append(x[j + 1])
        if j > 237:
            rhs.append(x[211 + (j - 242) // 5 * 6])
        rhs.append(f"← {x[233 if j == 237 else j - 3]}")
    script += f"""  simp only [{", ".join(lhs[:-1])}] at {x[231]}
  simp only [{", ".join(rhs)}] at {x[266]}
"""
    return script, [(None, f"({x[231]}.symm.trans {x[266]})"), *known[267:271],
                    (None, f"(by funext j; fin_cases j; exacts [{', '.join(x[271:])}])")]


def reveal_tail(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Bind both Merkle batches to the sample, then combine the four switch contributions."""
    facts, x = zip(*known)
    assert kind == "ret" and not way and len(x) == 165
    script = f"""  rw [{x[0]}, {x[3]}] at {x[2]}
  rw [show {x[34]} = 2 by omega] at {x[38]}
  rw [MerkleBatch.Spec, {", ".join(x[43:48])}] at {x[48]}
  rw [MerkleBatch.Spec, {", ".join(x[49:54])}] at {x[54]}
  rw [SaltedFold.Spec, {x[55]}, {x[56]}, {x[58]}] at {x[57]}
  rw [PlainSumcheck.Spec, {", ".join([*x[75:78], *x[79:82]])}] at {x[78]}
  rw [H.2.2.1, mul_one] at {x[82]} {x[84]} {x[86]}
  rw [{x[83]}] at {x[84]}
  rw [{x[85]}] at {x[86]}
  rw [{x[87]}, {x[88]}, {x[90]}] at {x[89]}
"""
    terms = [x[106]]
    for i, j in enumerate((91, 109, 126, 143)):
        item = x[j:j + 17]
        d = facts[j + 4]["size"]
        assert facts[j + 4]["kind"] == "eq" and facts[j + 11] is None
        args = ", ".join([*item[8:11], item[12], item[7]])
        script += f"""  rw [{item[1]}, {item[3]}] at {item[2]}
  rw [{item[0]}] at {item[6]}
  simp only [SwitchSums.Query.Spec, {args}] at {item[11]}
  rw [{item[5]}] at {item[14]}
  have w{i} := RevealWeights.combined m _ {d} (by decide) (by decide)
    {item[2]} {item[4]} {item[6]} {item[11]} {item[14]}
"""
        terms.extend([item[13], f"w{i}", *x[j + 15 + int(i == 0):j + 17 + int(i == 0)]])
    script += f"""  simp only [{", ".join(terms[:-1])}] at {x[159]}
  rw [{x[160]}, ← {x[161]}] at {x[162]}
  rw [{x[160]}, ← {x[163]}] at {x[164]}
"""
    check = f"RevealFresh.checks m fp H.2.2.1 " + " ".join(x[59:66])
    openings = "⟨" + ", ".join([x[2], x[38], x[48], x[54], x[57], check]) + "⟩"
    plain = "⟨" + ", ".join(x[j] for j in (78, 82, 84, 86, 89)) + "⟩"
    spots = "⟨" + ", ".join([*x[67:69], f"({x[69]}.trans {x[66]})", *x[70:75]]) + "⟩"
    return script, [(None, a) for a in (openings, spots, plain, f"({x[159]}.symm.trans {x[162]})", x[164])]


def reveal_suffix(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    facts, x = zip(*known)
    assert not way and len(facts) == 14
    steps = [f"(congrArg (ef m) ({x[j + 2]}.trans {x[j]})).trans {x[j + 1]}" for j in (10, 7, 4, 1)]
    eq = "by\n      intro i hi\n      interval_cases i\n" + "\n".join(
        f"      · exact {proof}" for proof in steps)
    return "", [(None, f"(congrArg (ef m) {x[13]}.symm).trans H.2.2.2"),
                (None, f"(congrArg (ef m) {x[0]}.symm).trans H.2.2.1"), (None, eq)]


def reveal_group(i: int, kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Use the two Horner steps of each quadratic, then the optional switch evaluation."""
    facts, x = zip(*known)
    count = 6 if i == 0 else 4
    assert not way and 0 <= i <= 4
    script = f"""  have check : RevealSums.Group.Post m {i} fp := by
    intro init
    change ef m (cell m (fp + 479)) = 0 at init
    have sum0 : ef m (cell m (fp + 479)) = RevealSums.subtotal m fp {i} 0 :=
      init.trans (RevealSums.zero m fp {i}).symm
"""
    for j in range(count):
        start = 12 * j
        end = start + 11 + int(j + 1 == count and i < 4)
        assert facts[start]["op"] == "deref" and facts[start]["s1"] == j
        equations = ", ".join([f"← {x[start]}", *x[start + 1:end]])
        dst = facts[end]["res"]["fp"]
        script += f"""    have sum{j + 1} := RevealSums.next m fp {i} {j} (w := ef m (fp + {dst})) sum{j} (by
      simpa only [RevealSums.row, RevealSums.horner, SaltedBatches.slot, Nat.reduceAdd,
        Nat.reduceMul, guest_code, add_zero, {equations}] using {x[end]})
"""
    k = count * 12
    extra = []
    if i < 4:
        spec = x[k + 5]
        args = ", ".join([*x[k + 1:k + 5], x[k + 6]])
        script += f"    simp only [SwitchSums.Mask.Post, {args}] at {spec}\n"
        extra = [x[k - 1], spec, x[k + 7]]
        k += 8
    terms = [*extra, x[k], f"← {x[k + 1]}", x[k + 2], *x[k + 3:k + 4 + int(i == 0)], f"sum{count}"]
    if i == 0:
        terms.append("init")
    last = k + 4 + int(i == 0)
    script += f"    simp only [{', '.join(terms)}] at {x[last]}\n    exact {x[last]}\n"
    fields = [(None, "check")]
    if i == 4:
        script += f"  rw [{x[53]}, {x[54]}] at {x[55]}\n  rw [← {x[56]}] at {x[57]}\n"
        fields.append((None, f"{x[55]}.symm.trans {x[57]}"))
    return script, fields


def reveal_rows(kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Bind each receipt and its padding checks to the pointer used for the revealed member."""
    facts, x = zip(*known)
    reads = [j for j, c in enumerate(facts) if c is None]
    assert not way and reads[:3] == [1, 5, 13] and len(reads) == 29
    ptrs = {c["res"]["m"]: j for j, c in enumerate(facts) if c and c["op"] == "add"}
    script = ""
    for j in reads:
        dst = f", ← {x[j + 3]}" if j > 13 else ""
        script += f"  rw [{x[j - 1]}, {x[j + 1]}, {x[j + 2]}{dst}] at {x[j]}\n"
    aliases = []
    for group in range(335, 340):
        outer = ptrs[group]
        inner = ptrs[facts[outer]["c"]["m"]]
        aliases.append(f"({x[outer]}.trans {x[inner]})")
    dirs = (f"⟨{x[16]}, {x[17]}, by\n      intro i hi\n      interval_cases i\n" +
            "\n".join(f"      · exact {p}" for p in aliases) + "⟩")
    rows = ".nil"
    for j in reversed(reads[3:]):
        rows = f"(.cons {x[j]} {rows})"
    fields = [x[1], x[5], *x[8:12], x[13], dirs, rows]
    return script, [(None, value) for value in fields]


def base_eval(n: int, kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """Check both power tables and the dot products at their actual block offsets."""
    facts, x = zip(*known)
    dots = [j for j, c in enumerate(facts) if c["op"] == "ext"]
    count = len(dots) - 1
    assert kind == "ret" and not way and n >= 16 and count == (n + 15) // 16
    assert facts[-1]["size"] == count
    script = f"""  have inner : BasePowers m (cell m (fp + 3)) (cell m (fp + 6)) 16 := by
    rw [{x[0]}]
    refine ⟨{x[1]}.symm, ?_⟩
    intro j hj
    have lt : j < 15 := by omega
    interval_cases j <;> simp only [guest_code, Nat.reduceAdd, add_zero]
    exacts [{", ".join(x[2:17])}]
  have outer : BlockedEval.Scales m (cell m (fp + 4)) (cell m (fp + 3) ^ 16)
      (fp + 23) {count} := by
    refine ⟨{x[17]}, ?_⟩
    intro j hj
"""
    if count == 1:
        script += "    omega\n"
    else:
        script += f"""    have stride := BlockedEval.ratio inner
      (w := cell m (fp + {facts[18]["res"]["m"]})) (by rw [{x[0]}]; simpa only [guest_code] using {x[18]})
    rw [← stride]
    have lt : j < {count - 1} := by omega
    interval_cases j {';' if count == 2 else '<;>'} simp only [guest_code, Nat.reduceAdd, add_zero]
    exacts [{", ".join(x[19:dots[0]])}]
"""
    block_sums = facts[dots[0]]["res"]["fp"]
    for block in reversed(range(count)):
        j = dots[block]
        assert facts[j]["size"] == min(16, n - 16 * block)
        coeff = "cell m (fp + 2)"
        if block:
            script += f"  rw [{x[j - 1]}] at {x[j]}\n"
            coeff += f" + {80 * block}"
        script += f"""  have block{block} : BlockedEval.Pieces m (cell m (fp + 3))
      ({coeff}) (fp + {block_sums + 5 * block}) {n - 16 * block} {count - block} := by
"""
        dot = f"(BlockedEval.value inner (by decide) (by decide) {x[j]})"
        if block == count - 1:
            script += f"    exact .last {dot}\n"
        else:
            script += f"""    refine .more (n := {n - 16 * (block + 1)}) {dot} ?_
    simpa only [guest_code] using block{block + 1}
"""
    outer = x[-1] if count > 1 else f"(BlockedEval.one {x[-1]})"
    return script, [(None, f"BlockedEval.result block0 outer (by decide) {outer}")]


def mask_sum(n: int, kind: str, known: InstructionFacts, way: str) -> tuple[str, InstructionFacts]:
    """The long out-of-domain polynomial uses Horner's rule. Only its last value meets the loop."""
    assert kind == "ret" and not way
    facts, x = zip(*known)
    ext = [i for i, c in enumerate(facts) if c and c["op"] == "ext"]
    assert len(ext) == 2 * n + 4
    clean = [c or {"op": "call"} for c in facts]
    script = ""
    for i in ext[:2 * n]:
        rewrites = closure(clean, cells(facts[i]))
        if rewrites:
            rules = ", ".join([x[j] for j in rewrites] + ["guest_code"])
            script += f"  simp only [{rules}] at {x[i]}\n"
    end = facts[ext[2 * n - 1]]["res"]["fp"]
    proof = ".zero m"
    for j in range(n):
        dot, add = (x[ext[2 * (n - 1 - j) + k]] for k in (0, 1))
        if j == 0:
            add = f"(by simpa only [Nat.mul_zero, natToF_zero, add_zero] using {add})"
        proof = f".succ m {dot} {add}\n      ({proof})"
    script += f"""  have poly : HornerAt m (ef m (cell m (fp + 3))) (cell m (fp + 2)) {n}
      (cell m (fp + 2) + {5 * n}) (fp + {end}) := by
    exact {proof}
  simp only [{x[ext[2 * n - 1] - 1]}, {x[4]}, guest_code] at {x[ext[2 * n]]}
"""
    selected = ["(by decide)", "(by decide)", *x[:4], "poly", *x[-13:-10], *x[-9:]]
    return script, [(None, field) for field in selected]


def zk(code: list[dict], labels: list[list], namespace: str) -> str:
    """The masked reader binds the header, draws and quotient before returning."""
    out = header(namespace, "Zk", "`zk_recursion`: the reader of a masked proof returns",
                 ["Piop", "Receive", "Sample", "EqMle", "Powers", "Eq", "Air", "NextMle", "Grinding",
                  "Decompose", "Merkle", "Sumloop", "Expand", "Final", "ReceiveEf"],
                 ["Guest.Stir", "Guest.MaskedEnd"])
    at = dict(map(tuple, labels))
    top = [pc for n, pc in labels if n.startswith("@function_zk_recursion_n_pads=")]
    if not top:  # (the node reads proofs that are not masked)
        return out + f"end {namespace}.Zk\n"
    names = {pc: n[len("@function_"):] for n, pc in labels if n.startswith("@function_")}
    given = lambda k: f"(by rw [⟪{k}⟫]; rfl)"
    terms = terms_of(labels)
    quotient = at["@function_zk_gkr_quotient_n_vars=24"]
    pad_check = at["@function_zk_check_pad_weights_n_pads=1768"]
    pad_loop, = [pc for pc in calls(run(code, pad_check)) if names[pc].startswith("@loop_")]
    folds: dict[int, str] = {}
    fold_loops: dict[int, tuple[int, str]] = {}
    row_loops: dict[int, tuple[str, int, str]] = {}
    spot_loops: set[int] = set()
    for frame, name in names.items():
        if not name.startswith("zk_fold_rows_r="):
            continue
        eq, turn = calls(run(code, frame))
        width = int(names[eq].removeprefix("compute_eq_mle_extension_n="))
        base = str(name.endswith("=0")).lower()
        count = code[turn]["a"]["c"]
        folds[frame] = f" m {base} {width} {count}"
        fold_loops[turn] = (count, f" m {base} {width}")
    mask_loops: dict[int, int] = {}
    for degree in (3, 11):
        start = at[f"@function_zk_sumcheck_degree={degree}"]
        turn, = [pc for pc in calls(run(code, start)) if names[pc].startswith("@loop_")]
        mask_loops[turn] = degree
    terms.update({
        "fs_grinding": lambda c: (
            f"(fun s => Grinding.grinding permute m hm {c[3]} (by decide) s {given(3)})", True),
        "checked_decompose_bits_small_value_const_n_bits=9": lambda c: (
            "Decompose.decompose_9 permute m", True),
        "sumcheck_verify_degree=2": lambda c: ("Sumloop.sumcheck permute m hones h32", True),
        "sumcheck_verify_with_grinding_degree=2": lambda c: (
            f"Sumloop.ground permute m hm hones h32 {c[5]} (by decide) {given(5)}", True)})
    for name in names.values():
        k = re.findall(r"\d+", name)
        if name.startswith("decompose_and_verify_merkle_batch_const_height="):
            terms[name] = lambda c, k=k: (f"Merkle.batch_{k[0]}_{k[1]} permute m hm", True)
        elif name.startswith("expand_from_univariate_ext_const_n="):
            terms[name] = lambda c, k=k: (f"Expand.ext_{k[0]} permute m h32", True)
        elif name.startswith("expand_from_univariate_base_const_n="):
            terms[name] = lambda c, k=k: (f"Expand.base_{k[0]} permute m", True)
        elif name.startswith("eval_multilinear_coeffs_rev_n="):
            terms[name] = lambda c, k=k: (f"Final.coeffs_{k[0]} permute m h32", True)
        elif name.startswith("fs_receive_ef_n="):
            terms[name] = lambda c, k=k: (f"ReceiveEf.receive_ef_{k[0]} permute m", True)
        elif name.startswith("fs_sample_chunks_n_chunks=") and int(k[0]) < 2:
            terms[name] = lambda c, k=k: (f"Sample.sample_{k[0]} permute m", False)
    # what the theorems elsewhere ask: of the memory, and of what `main` lays
    asked = {"hm": "H.1", "hones": "H.2.1", "h32": "H.2.2.1", "h8": "H.2.2.2"}
    held = [("H", "m.size ≤ 2 ^ 26 ∧ Ones m ∧ ef m 32 = 1 ∧ ef m 8 = 0")]
    where = {id(c): pc for pc, c in enumerate(code)}
    done = {}  # the functions read here, by address: the term

    def entry(to, consts):
        if names[to] in terms:
            term, counted = terms[names[to]](consts)
            return re.sub(r"\b(hm|hones|h32|h8)\b", lambda x: asked[x.group(1)], term), counted
        return done[to], True

    def flat(path):
        for kind, c in path:
            if kind == "branch":
                yield from flat(c["zero"])
                yield from flat(c["one"])
            else:
                yield kind, c

    def exact(make, lean):  # with the hypothesis if a proof names it, but to hand it on
        text = make(held)
        uses = re.sub(rf"{lean}_(step|chunks_\d+) permute m H", "", text)
        if len(re.findall(r"\bH\b", uses)) > text.count("(H : "):
            return text, " H"
        return make([]), ""

    def read_fn(pc):
        nonlocal out
        name = names[pc]
        lean = f"turns_{pc}" if name.startswith("@loop_") else re.sub(r"\W+", "_", name).strip("_")
        whole, tables = list(flat(run(code, pc))), []
        if whole[-1][0] == "ret" and whole[-1][1]["dest"] != {"m": 0}:
            # the queries' chunks, a table by their count: the code's
            dec = max(t for t, (kind, c) in enumerate(whole) if kind == "call"
                      and names[c["to"]].startswith("checked_decompose_bits_small_value"))
            count, = [c["res"]["c"] for kind, c in whole[:dec] if kind == "fact"
                      and c["op"] == "deref" and (c["s0"], c["s1"]) == (whole[dec][1]["frame"], 2)]
            chunks = (count + 7) // 8

            def index(t, items):
                said = max(i for i, (c, n) in enumerate(items) if c is None)
                two = next(n for c, n in reversed(items[:said]) if c and c["op"] == "deref"
                           and c["s1"] == 2 and c["res"] == {"c": count})
                facts = [n for _, n in items[said:said + 28]]
                return (f"(⟨{chunks}, {'le_rfl, ' if chunks else ''}by decide, "
                        f"Guest.chunks_const {count} (by decide) ({two}.trans rfl)\n      "
                        f"{lines(facts, 6, sep='')}⟩ :\n      ∃ k, "
                        f"{f'{chunks} ≤ k ∧ ' if chunks else ''}k < {chunks + 1} ∧ "
                        f"cell m (fp + {t['arg']}) = natToF k)")
            sample = entry(at[f"@function_fs_sample_chunks_n_chunks={chunks}"], {})[0]
            tables = [lambda *a, hyps=held: dict(
                name=f"{lean}_chunks", hyps=lambda k: hyps, index=index,
                spec=lambda k, c: f"Sampled permute m {k} ({c[2]}) ({c[3]}) ({c[4]})",
                callees={chunks: (sample, False)})]
            whole = list(flat(run(code, pc, tables=tables)))
        calls = [(t, c) for t, (kind, c) in enumerate(whole) if kind == "call"]
        if name == "zk_mask_spot_checks_n_rounds=4":
            turn, = [c["to"] for _, c in calls if names[c["to"]].startswith("@loop_")]
            spot_loops.add(turn)
        if name.startswith(("zk_query_weights_r=", "zk_switch_mask_value_r=", "zk_whir_open_n_rounds=")):
            turn, = [c["to"] for _, c in calls if names[c["to"]].startswith("@loop_")]
            if name.startswith("zk_whir_open_n_rounds="):
                row_loops[turn] = ("fresh", 5, "")
            else:
                expand, = [c["to"] for kind, c in flat(run(code, turn)) if kind == "call"
                           and names[c["to"]].startswith("expand_from_univariate_base_const_n=")]
                width = int(names[expand].removeprefix("expand_from_univariate_base_const_n="))
                if name.startswith("zk_query_weights_r="):
                    row_loops[turn] = ("query", 3, f" {width}")
                else:
                    row_loops[turn] = ("mask", 3, f" {width - 1} {code[turn]['a']['c']}")
        for _, c in calls:
            if names[c["to"]] not in terms and c["to"] not in done:
                read_fn(c["to"])
        callees = {c["to"]: (lambda consts, to=c["to"]: entry(to, consts)) for _, c in calls}
        tabled = lambda hyps: [lambda *a, t=t: t(*a, hyps=hyps) for t in tables]
        facts = sum(kind == "fact" for kind, _ in whole)
        if pc == quotient:
            text = masked_quotient(code, pc, lean, where, whole, callees, held)
            h = " H"
        elif name == "zk_add_scaled_n=41":
            text = seg(code, pc, None, lean, "SpotRow.Add", callees, on=" m", bundle=spot_add)
            h = ""
        elif name == "zk_mask_spot_checks_n_rounds=4":
            text = seg(code, pc, None, lean, "SpotChecks", callees, held, tables=tabled(held),
                       bundle=spot_checks)
            h = " H"
        elif pc in spot_loops:
            text = loop(code, pc, lean, "FixedLoop", callees,
                        on=" m 38 FRAME 7 (SpotRow.turn m)", bundle=spot_turn)
            h = ""
        elif name.startswith(("zk_query_weights_r=", "zk_switch_mask_value_r=")):
            turn, = [c["to"] for _, c in calls if c["to"] in row_loops]
            row, _, params = row_loops[turn]
            n = code[turn]["a"]["c"]
            d = int(params.split()[0])
            pack = partial(mask_sum, n) if row == "mask" else (
                lambda k, xs, w: ("", [(None, "(by decide)")] * 2 + xs[1:]))
            if row == "mask":
                def finish_mask(*args):
                    script, fields = pack(*args)
                    proof = lines([x for _, x in fields], 6, sep="")
                    return script, [(None, f"SwitchSums.Mask.of m {n} {d}\n      {proof}")]
                text = seg(code, pc, None, lean, "SwitchSums.Mask", callees, held,
                           on=f" m {n} {d}", bundle=finish_mask)
                h = " H"
            else:
                text = fn(code, pc, lean, "SwitchSums.Query", callees, on=f" m {n} {d}", bundle=pack)
                h = ""
        elif name.startswith("zk_eval_on_base_n="):
            n = int(name.split("=")[1])
            text = seg(code, pc, None, lean, "BlockedEval", callees, on=f" m {n}", bundle=partial(base_eval, n))
            h = ""
        elif name.startswith("zk_code_switch_r="):
            round_id = int(name.split("=")[1])
            text = seg(code, pc, None, lean, "SaltedSwitch", callees, held, f" permute m {round_id}",
                       tables=tabled(held), bundle=salted_switch)
            h = " H"
        elif pc in row_loops:
            row, arity, params = row_loops[pc]
            n = code[pc]["a"]["c"]
            bounds = " (by decide) (by decide)" if row == "query" else ""
            step = f"SwitchRows.{row}_step m{params}{bounds}"
            text = loop(code, pc, lean, "FixedLoop", callees,
                        on=f" m {n} FRAME {arity} (SwitchRows.{row} m{params})",
                        bundle=lambda *a: fixed_turn(step, *a, arity=arity))
            h = ""
        elif pc in fold_loops:
            count, args = fold_loops[pc]
            text = loop(code, pc, lean, "FixedLoop", callees, on=f" m {count} FRAME 3 (SaltedFold.turn{args})",
                        bundle=lambda *a: fixed_turn(f"SaltedFold.step{args}", *a))
            h = ""
        elif pc in folds:
            text = fn(code, pc, lean, "SaltedFold", callees, held, folds[pc],
                      bundle=lambda k, xs, w: ("", xs + [(None, "(by decide)")]))
            h = " H"
        elif pc == pad_loop:
            text = loop(code, pc, lean, "PadRows", callees, on=" m FRAME", bundle=pad_columns)
            h = ""
        elif pc == pad_check:
            text = seg(code, pc, None, lean, "PadWeights", callees, held)
            h = " H"
        elif pc in mask_loops:
            degree = mask_loops[pc]
            text = loop(code, pc, lean, "MaskedRounds", callees, held, f" permute m {degree} FRAME",
                        bundle=lambda *args: masked_turn(degree, *args))
            h = " H"
        elif any(kind == "tail" for kind, _ in whole):
            text, h = exact(lambda hyps: loop(code, pc, lean, None, callees, hyps, plain=True),
                            lean)
        elif name.startswith("zk_sumcheck_degree="):
            degree = int(name.split("=")[1])
            text = seg(code, pc, None, lean, "MaskedSum", callees, held, f" permute m {degree}")
            h = " H"
        elif facts <= 250:
            text, h = exact(lambda hyps: fn(code, pc, lean, None, callees, hyps,
                                            tables=tabled(hyps), plain=True), lean)
        else:
            # in parts, each some hundred and fifty instructions: cut where no call or jump
            # by an index after it has what it reads before it, and not from the count of
            # the queries on
            first = {}
            for t, c in calls:
                u = first[t] = t
                while u and not (whole[u - 1][0] == "call"
                                 and whole[u - 1][1]["frame"] == c["frame"]):
                    u -= 1
                    if whole[u][0] == "fact" and whole[u][1].get("s0") == c["frame"]:
                        first[t] = u
            for t, (kind, c) in enumerate(whole):
                if kind == "switch":
                    first[t] = min(c["add"], c["idx"])
            if tables:
                first[len(whole)] = first[dec]
            seals, blocks = [], []
            if pc in top:
                gkr, = [t for t, c in calls if c["to"] == quotient]
                seals = [t for t, c in calls if t > gkr and names[c["to"]] == "fs_receive_chunks_n_chunks=1"]
                assert len(seals) == 82, len(seals)
                # The postcondition of a receive also needs both returned pointers and all three zeroes.
                for t in seals:
                    first[t + 5] = first[t]
            sealed_ends = lookup_cuts(whole) if seals else set()
            air_ends = {t for t, (kind, f) in enumerate(whole) if seals and kind == "fact"
                        and (f.get("res") == m_(15905) or
                             f.get("res", {}).get("fp") in [9511, 16045, 16176, 16575, 16627,
                                                            17004, 17056, 17811, 17880, 18005,
                                                            18266, 18517] or
                             f.get("b") == {"fp": 17868})}
            batches = set()
            if name.startswith("zk_whir_open_n_rounds="):
                # After the first mask root, then after each group of saved roots and weights.
                batches = {t for t, (kind, c) in enumerate(whole) if kind == "fact" and
                           ((c["op"] == "add" and c["res"].get("m") in (141, 164, 165, 166, 167, 339))
                            or (c["op"] == "add" and c["res"] == {"c": 8} and c["c"] == {"m": 479})
                            or (c["op"] == "ext" and c["kind"] == "add" and
                                (c["res"].get("fp") in (693, 846, 999, 1152) or
                                 (c["res"] == {"fp": 1308} and c["b"] == {"fp": 1314})))
                            or c.get("res") == {"fp": 115})}
                assert len(batches) == 13
            cuts, last, start = [], 0, pc
            for t in range(len(whole) - 1):
                if batches:
                    if t not in batches:
                        continue
                elif air_ends and last > seals[-1] and last <= max(air_ends):
                    if t not in air_ends:
                        continue
                elif seals and last < seals[-1]:
                    if t not in sealed_ends:
                        continue
                elif sum(kind == "fact" for kind, _ in whole[last:t + 1]) < 150 or any(
                        u <= t < v for v, u in first.items()):
                    continue
                if whole[t][0] == "call":
                    stop = whole[t][1]["ret"]
                elif whole[t][0] == "fact" and whole[t + 1][0] == "fact":
                    stop = where[id(whole[t + 1][1])]
                else:
                    continue
                if seals and last < seals[-1]:
                    blocks.append((start, stop, [i for i in seals if last <= i <= t]))
                else:
                    cuts.append((start, stop))
                start, last = stop, t + 1
            text, used = "", []
            if blocks:
                text = sealed_parts(code, pc, lean, whole, blocks, callees, held)
                used.append(["H"])
            specs = {
                2: "MaskedAir.Initial", 3: "MaskedAir.Line", 4: "MaskedAir.Batch",
                5: "MaskedStart.Start", 6: "MaskedStart.Exec", 7: "MaskedStart.ExecAir",
                8: "MaskedStart.Ext", 9: "MaskedStart.ExtAir", 10: "MaskedStart.Perm",
                11: "MaskedStart.PermAir", 12: "PadWeights.Call",
                13: "MaskedEnd.Global", 14: "MaskedEnd.Exec",
                15: "MaskedEnd.Ext", 16: "MaskedEnd.Perm",
            } if blocks else {}
            if batches:
                specs = {1: "SaltedBatches.Start", 6: "SaltedBatches.Last", 7: "Reveals",
                         8: "RevealSums.Suffix", 13: "RevealSums.Balance",
                         14: "RevealFresh.Tail",
                         **{j: "RevealSums.Group" for j in range(9, 13)},
                         **{j: "SaltedBatches.Turn" for j in range(2, 6)}}
            for i, (a, b) in enumerate(cuts + [(start, None)], len(used) + 1):
                text += seg(code, a, b, f"{lean}_{i}", specs.get(i), callees, held,
                            tables=tabled(held) if b is None else (), used=used, plain=i not in specs,
                            **({"bundle": partial(salted_batch, i),
                                "on": f" permute m {i - 2}" if 2 <= i <= 5 else " permute m"}
                               if batches and i <= 6 else
                               {"bundle": reveal_rows} if batches and i == 7 else
                               {"bundle": reveal_tail} if batches and i == 14 else
                               {"bundle": reveal_suffix, "on": " m"} if batches and i == 8 else
                               {"bundle": partial(reveal_group, i - 9),
                                "on": f" m {i - 9}" if i < 13 else " m"}
                               if batches and i in range(9, 14) else
                               {"bundle": masked_products} if blocks and i in (6, 8, 10) else
                               {"bundle": masked_selectors} if blocks and i in (14, 15, 16) else {}))
            h = " H" if any(used) else ""
            name, post, result, facts = lean, "True", "trivial", {}
            if batches:
                post = "RevealFresh.Checked permute m fp"
                facts = {j: f"p{j}" for j in range(1, 15)}
                result = ("⟨⟨p1, p2, p3, p4, p5, p6⟩, p7, "
                          "⟨p8, p9, p10, p11, p12, p13⟩, p14⟩")
            if blocks:
                name, post = f"{lean}_trace", "MaskedEnd.Checked permute m fp"
                facts = {1: "front", 2: "initial", 3: "line", 4: "batch"}
                facts.update({5: "start", 6: "ex", 7: "execAir", 8: "ext", 9: "extAir",
                              10: "perm", 11: "permAir", 12: "opening", 13: "globals",
                              14: "execSum", 15: "extSum", 16: "permSum"})
                result = ("⟨⟨⟨front, initial, line, batch⟩, start, ex, execAir, ext, extAir, perm, permAir⟩, "
                          "opening, globals, execSum, extSum, permSum⟩")
            steps = "".join(f"  obtain ⟨_, l{i}, s, {facts.get(i, '-')}⟩ := "
                            f"{lean}_{i} permute m{' H' if u else ''} s\n"
                            for i, u in enumerate(used, 1))
            text += f"""theorem {name} {{n d : ℕ}} {{fp : F}} {f"({held[0][0]} : {held[0][1]})" if h else ""}
    (s : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧ {post} := by
{steps}  exact ⟨_, by omega, s, {result}⟩

"""
            if blocks:
                text += f"""theorem {lean} {{n d : ℕ}} {{fp : F}} (H : {held[0][1]})
    (s : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧
      Reader.Header permute m true fp := by
  obtain ⟨_, le, rest, data⟩ := {name} permute m H s
  exact ⟨_, le, rest, data.inputs.air.columns.1.1⟩

"""
        out += text
        done[pc] = f"{lean} permute m{h}"

    for pc in top:
        read_fn(pc)
    return out + f"end {namespace}.Zk\n"


FAMILIES = {"Receive": receive, "Sample": sample, "Trailing": trailing, "Grinding": grinding,
            "Sumcheck": sumcheck, "Commit": commit, "Powers": powers, "Expand": expand,
            "Decompose": decompose, "Log2": log2, "EqMle": eqmle,
            "NextMle": nextmle, "Absorb": absorb, "Eq": eqs, "Hashing": hashing,
            "Merkle": merkle, "Dot": dots, "Stir": stir, "Sumloop": sumloop, "ReceiveEf": receive_ef, "Final": final, "Params": params, "Whir": whir, "Open": opening, "Gkr": gkr, "Piop": piop, "Air": air, "Reduce": reduce, "Zk": zk, "Recursion": recursion}

def parametrize(text):
    """A family's file for `program caps` (`--param`): `caps : Caps` a variable, and the program
    `program caps` wherever the code, not a comment, names it. (The proofs name `k` for other
    things.)"""
    assert re.search(r"\bcaps\b", text) is None
    text = text.replace("variable (permute : List F → List F) (m : Memory)\n",
                        "variable (permute : List F → List F) (m : Memory) {caps : Caps}\n", 1)
    parts = re.split(r"(/-.*?-/|--[^\n]*)", text, flags=re.S)
    return "".join(part if i % 2 else re.sub(r"(?<![\w.'])program(?![\w'])", "(program caps)", part)
                   for i, part in enumerate(parts))


if __name__ == "__main__":
    args = sys.argv[1:]
    param = "--param" in args
    args = [a for a in args if a != "--param"]
    program, namespace, directory = args[:3]  # then, to write some only: their names
    with open(program) as f:
        d = json.load(f)
    for name, family in FAMILIES.items():
        if len(args) > 3 and name not in args[3:]:
            continue
        text = family(d["code"], d["labels"], namespace)
        with open(f"{directory}/Gen{name}.lean", "w") as f:
            f.write(parametrize(text) if param else text)
