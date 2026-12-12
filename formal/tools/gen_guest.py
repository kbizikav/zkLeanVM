#!/usr/bin/env python3
"""Writes the proofs of a compiled program's families of functions: the functions the compiler
specializes by a constant, one by value, whose proofs differ as their instructions do.

  python3 tools/gen_guest.py PROGRAM.json ZkGuest.Node ZkGuest/Node

PROGRAM.json is the one `gen_program.py` reads. Each family is a file `DIR/Gen<Family>.lean`
(not in the repository): a theorem by member, read off its instructions by `Guest.Sem`. A member
whose instructions are not of the shape its family's proof is written for stops the generation.
"""
import json
import sys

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
{imports}public import ZkGuest.Chain
public import ZkLeanVM.Guest.Bits

@[expose] public section

/-!
# {doc}

Written by `tools/gen_guest.py` (`./check-all.sh guest`).
-/

namespace {namespace}.{family}

open ZkStatement ZkLeanVM ZkLeanVM.Guest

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


def run(code, pc, until=None):
    """The run of a function whose branches are tests that fail on one side, up to its return:
    the instructions executed, each a `fact` (it leaves one), a `goto`, a `test` (it passes by
    its jump, the other side being an `assert False` after so many jumps) or the `ret`: the
    jump to an address read from the memory, which ends it. Or up to `until`."""
    out = []
    while True:
        if pc == until:
            return out
        c = code[pc]
        if c["op"] == "jump" and "m" in c["dest"]:  # the return, or a call from a table
            return out + [("ret", c)]
        if goto(code, pc) is not None:
            out.append(("goto", c))
            pc = goto(code, pc)
        elif c["op"] == "jump" and c["cond"] == {"c": 1} and "c" in c["dest"]:
            # a call: on at its return address, the last written at the new frame
            frame = c["fp"]["m"]
            ret = next(k["res"]["c"] for kind, k in reversed(out) if kind == "fact"
                       and k["op"] == "deref" and (k["s0"], k["s1"]) == (frame, 0))
            out.append(("call", {"to": c["dest"]["c"], "frame": frame, "ret": ret}))
            pc = ret
        elif c["op"] == "jump":
            other, jumps = pc + 1, 0
            while goto(code, other) is not None:
                other, jumps = goto(code, other), jumps + 1
            assert "c" in c["dest"] and c["fp"] == {"fp": 0} and code[other] == PANIC, (pc, c)
            out.append(("test", jumps))
            pc = c["dest"]["c"]
        else:
            out.append(("fact", c))
            pc += 1


def read(path, callees=None, said=None, pieces=None, chunk=12):
    """The Lean that reads a run from `h : After ..`, some steps at a time, down to
    `s : After ..` at the return, and the names it gives the facts, in order. A call is read
    by its function's theorem (`callees`: by address, the term and whether it gives a count of
    steps to take apart), and what that says is named in `said`: (the call's place in the run,
    the name). `pieces` are the same Lean by where in the run each part ends, for a proof that
    goes on between two."""
    out, names, where, hyp, i, j = "", [], {}, "h", 0, 0
    pieces = [] if pieces is None else pieces

    def name(lo, hi, prefix):
        facts = [t for t in range(lo, hi) if path[t][0] == "fact"]
        for k, t in enumerate(facts):
            where[t] = f"{prefix}{k}"
            names.append(where[t])
        return facts

    while i < len(path):
        end = min(i + chunk, len(path))
        stop = next((t for t in range(i, end) if path[t][0] in ("test", "call")), None)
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
        out += f"  sem_simp at s\n  sem_split s with c{j}x\n"
        # (a test leaves a fact too, after these: its condition is zero or one)
        name(i, end if stop is None else stop, f"c{j}x")
        if stop is not None and path[stop][0] == "test":
            out += "  rcases s with ⟨-, hz, -⟩ | ⟨-, s⟩\n"
            out += "  · exact absurd (hz.trans (zero_mul fp)) one_ne_zero\n"
            if name(stop + 1, end, f"c{j}y"):
                out += f"  sem_split s with c{j}y\n"
        elif stop is not None:
            # the function's theorem, and back where the new frame says
            call = path[stop][1]
            term, counted = callees[call["to"]]
            wrote = [next(where[t] for t in range(stop - 1, -1, -1) if path[t][0] == "fact"
                          and path[t][1]["op"] == "deref"
                          and (path[t][1]["s0"], path[t][1]["s1"]) == (call["frame"], s1))
                     for s1 in (0, 1)]
            out += f"  replace s := {term} s\n"
            out += f"  obtain ⟨{'_, ' if counted else ''}s, k{j}⟩ := s\n"
            out += f"  rw [{wrote[0]}, {wrote[1]}] at s\n"
            said.append((stop, f"k{j}"))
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


def receive(code, labels, namespace):
    """`fs_receive_chunks(fs, n_chunks)` (fiat_shamir.py): chunks of the transcript absorbed."""
    out = header(namespace, "Receive",
                 "`fs_receive_chunks`: chunks read from the transcript, a function by count")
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
        out += f"""theorem receive_{k} {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    After permute program m n (d + {len(path)}) ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Received permute m {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}"""
        for i in pos + new + [len(facts) - 1]:
            c = facts[i]
            eqs = closure(facts, [x for x in cells(c) if c["op"] == "poseidon" or {"m": x} != c["res"]])
            if eqs:
                rules = lines([names[e] for e in eqs] + ["guest_code"], 4)
                out += f"  simp only [{rules}] at {names[i]}\n"
        zero = ", add_zero" if k == 1 else ""
        out += f"""  refine ⟨s, received_of permute m (k := {k - 1}) (C := fp + {base}) ?_
    (by simpa only [guest_code, Nat.reduceMul{zero}] using {names[new[0]]})
    (by simpa only [guest_code, Nat.reduceMul, Nat.reduceAdd] using {names[-1]}) {names[0]}.symm⟩
  simp only [Guest.Absorbs, guest_code]
  exact ⟨{lines([names[i] for i in pos] + ['trivial'], 4)}⟩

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
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Sampled permute m k (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
  interval_cases k
"""
    for k, _ in fam:
        out += f"  · exact ⟨_, sample_{k} permute m {'h32 ' if k >= 2 else ''}h⟩\n"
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
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ (cell m (fp + 2)).val % 2 ^ {b} = 0 := by
  have s := sem_of_after' permute program m size_le h {n + 1}
  sem_simp at s
  sem_split_mem s with a
  rw [a7] at a9
  obtain ⟨d', s, h127⟩ : ∃ d', After permute program m n d' ⟨{join}, fp⟩
      ∧ (cell m (fp + 16) = 127 → cell m (fp + 13) = 0) := by
    rcases s with ⟨hc, s⟩ | ⟨hc, s⟩
    · have s := sem_of_after' permute program m size_le s 3
      sem_simp at s
      sem_split s with b
      exact ⟨_, s, fun _ => b0.symm⟩
    · have s := sem_of_after' permute program m size_le s 1
      sem_simp at s
      refine ⟨_, s, fun h => ?_⟩
      rw [h] at a16
      rw [a17, add_eq_right.mp a16.symm, zero_mul] at hc
      exact absurd hc zero_ne_one
  have hv := val_chunks (lt_of_in m hm a1m a3m a2 a0 (by decide))
    (lt_of_in m hm a4m a6m a5 a0 (by decide)) (lt_of_in m hm a13m a15m a14 a12 (by decide))
    a8 a9 a10 a11 h127
  have s := sem_of_after' permute program m size_le s {len(tail) + 1}
  sem_simp at s
  sem_split_mem s with c
{script}  exact ⟨_, s, by omega⟩

"""
    out += f"""/-- Where the function for each count is. -/
def pcs : List ℕ := [{lines([str(pc) for _, pc in fam], 2)}]

/-- **`assert_trailing_bits_are_zeros`, by its count**: it returns to its caller, and the
value's low bits are zero. -/
theorem trailing (hm : m.size ≤ 2 ^ 26) (b : ℕ) (hb : b < {len(fam)}) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨natToF (pcs.getD b 0), fp⟩) :
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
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
    ∃ d', After permute program m n d' ⟨{join}, fp⟩ ∧ (cell m (fp + 33)).val % 2 ^ {b} = 0 := by
  rw [show (4 * natToF {b} + {base} : F) = {e} from by decide] at h
  have s := sem_of_after' permute program m size_le h 4
  sem_simp at s
  sem_split s with a
  obtain ⟨d', s, hz⟩ := Trailing.trailing_{b} permute m hm s
  rw [a0, a1] at s
  rw [a2] at hz
  have s := sem_of_after' permute program m size_le s 1
  sem_simp at s
  exact ⟨_, s, hz⟩

"""
    assert code[join:join + 6] == [
        {"op": "add", "a": {"c": 38}, "c": {"fp": 0}, "res": m_(37)},
        {**pos, "a": m_(15), "b": {"c": 8}, "res": {"fp": 38}},
        {"op": "deref", "s0": 15, "s1": 16, "res": m_(55)},
        {"op": "add", "a": {"c": 0}, "c": m_(55), "res": m_(54)},
        {"op": "add", "a": {"c": 0}, "c": m_(4), "res": m_(37)},
        RETURN], join
    cases = "".join(f"      · exact call_{b} permute m hm s\n" for b, _ in callees[1:])
    out += f"""/-- **`fs_grinding`**: it returns to its caller, the proof of work checked. The count of
bits is the caller's: one the table has. -/
theorem grinding (hm : m.size ≤ 2 ^ 26) (b : ℕ) (hb : b < {len(callees)}) {{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) (hbits : cell m (fp + 3) = natToF b) :
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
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
    exact ⟨_, s, fun _ => z0.symm, fun h => absurd rfl h⟩
  · have hb0 : b ≠ 0 := fun h0 => by
      rw [h0] at hbits
      exact one_ne_zero (hc.symm.trans (nz.1 hbits))
    have h := s
{indent(script, 2)}    rw [{x[11]}, {x[10]}, hbits] at s
    obtain ⟨d', s, hz⟩ : ∃ d', After permute program m n d' ⟨{join}, fp⟩
        ∧ (cell m (fp + 33)).val % 2 ^ b = 0 := by
      interval_cases b
      · exact absurd rfl hb0
{cases}    have s := sem_of_after' permute program m size_le s 6
    sem_simp at s
    sem_split s with t
    rw [{x[6]}] at {x[9]} t1 t2
    refine ⟨_, s, fun h => absurd h hb0, fun _ => ⟨fp + 16, ?_, ?_, ?_, ?_⟩⟩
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


def entries(code, name, base, stride, callees, spec, hyps=lambda k: ""):
    """The entries of a table of calls (`match_range` over calls of a family's functions, the
    `k`-th at `base + stride * k`), each a theorem `name_k`: the function is called, by its
    theorem (`callees`), and what that says (`spec`, of `k` and the frame's cells) holds of
    the caller's cells when the run is where the entries all go. Returns the Lean, that
    address, and the caller's cells for the function's."""
    # where they go: after the first's call returns
    first = pc = base + stride * min(callees)
    while code[pc]["op"] != "jump":
        pc += 1
    pc = next(c["res"]["c"] for c in reversed(code[first:pc])
              if c["op"] == "deref" and c["s1"] == 0 and c["s0"] == code[pc]["fp"]["m"])
    while goto(code, pc) is None:
        pc += 1
    join, out, mapped = goto(code, pc), "", None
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
    (h : After permute program m n d ⟨{stride} * natToF {k} + {base}, fp⟩) :
    ∃ d', After permute program m n d' ⟨{join}, fp⟩
      ∧ {statement} := by
  rw [show ({stride} * natToF {k} + {base} : F) = {e} from by decide] at h
{script}  rw [{lines([wrote[i] for i in cells_.used], 4)}] at {hyp}
  exact ⟨_, s, {hyp}⟩

"""
    return out, join, mapped


def table(code, pc, name, doc, callees, spec, hyps=lambda k: []):
    """A function that is a table of calls by one of its arguments (`match_range`), `callees`
    by that argument's value, each with what its theorem is applied to and `hyps`: the
    assumptions it takes, (name, statement) each. The theorem `name`: the function returns,
    `spec` holding of its cells, if the argument is one the table has."""
    stride, base, arg = code[pc]["a"]["c"], code[pc + 1]["a"]["c"], code[pc]["c"]["m"]
    a, b = code[pc]["res"], code[pc + 1]["res"]
    assert code[pc:pc + 3] == [
        {"op": "mul", "a": {"c": stride}, "c": m_(arg), "res": a},
        {"op": "add", "a": {"c": base}, "c": a, "res": b},
        {"op": "jump", "cond": {"c": 1}, "dest": b, "fp": {"fp": 0}}], pc
    ks = sorted(callees)
    assert ks == list(range(ks[0], ks[-1] + 1)), name

    def binders(hs):
        return "".join(f"({n} : {t}) " for n, t in hs)

    text, join, cells_ = entries(code, f"{name}_entry", base, stride, callees, spec,
                                 lambda k: binders(hyps(k)))
    assert code[join] == RETURN, (name, join)
    every = list(dict.fromkeys(h for k in ks for h in hyps(k)))
    cases = "".join(f"    · exact {name}_entry_{k} permute m{''.join(' ' + n for n, _ in hyps(k))}"
                    f" s\n" for k in ks)
    return text + f"""/-- {doc} -/
theorem {name} {binders(every)}(k : ℕ) {f'(hlo : {ks[0]} ≤ k) ' if ks[0] else ''}(hk : k < {ks[-1] + 1})
    {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩)
    (harg : cell m (fp + {arg}) = natToF k) :
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ {spec("k", cells_)} := by
  have s := sem_of_after' permute program m size_le h 3
  sem_simp at s
  sem_split s with a
  rw [a1, a0, harg] at s
  obtain ⟨d', s, hr⟩ : ∃ d', After permute program m n d' ⟨{join}, fp⟩
      ∧ {spec("k", cells_)} := by
    interval_cases k
{cases}  replace s := sem_of_after' permute program m size_le s 1
  sem_simp at s
  sem_split s with r
  exact ⟨_, s, hr⟩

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
                 "a sumcheck, a function by count and degree", ["Receive"], ["ZkGuest.Sumcheck"])
    for deg, k, pc in fam:
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        at = {t: i for i, t in enumerate(t for t, (kind, _) in enumerate(path) if kind == "fact")}
        said, pieces = [], []
        script, x = read(path, callees, said, pieces)
        ones = "(hones : Ones m) (h32 : ef m 32 = 1) " if k else ""
        out += f"""theorem sumcheck_{deg}_{k} {ones}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Rounds permute m {deg} {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 5))
        (cell m (fp + 6)) (cell m (fp + 4)) := by
"""
        if k == 0:
            out += script
            assert facts == [{"op": "add", "a": {"c": 0}, "c": m_(5), "res": m_(2)},
                             {"op": "add", "a": {"c": 0}, "c": m_(6), "res": m_(3)}], pc
            out += f"  exact ⟨_, s, {x[0]}.symm, {x[1]}.symm⟩\n\n"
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
        out += f"""  refine ⟨_, s, ?_⟩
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
    out = header(namespace, family, doc, (), ["ZkGuest.Arith"])
    for n, pc in members(labels, prefix):
        path = run(code, pc)
        facts = [c for kind, c in path if kind == "fact"]
        assert len(facts) + 1 == len(path), (prefix, n)
        script, x = read(path)
        out += f"""theorem {name}_{n} {'(h32 : ef m 32 = 1) ' if one(n) else ''}{{n d : ℕ}} {{fp : F}}
    (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ {spec(n)} := by
{script}  refine ⟨_, s, ?_⟩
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
    return leaves(code, labels, namespace, "EqMle", "`compute_eq_mle_extension`: the table of "
                  "`eq(point, ·)`, a function by count of coordinates",
                  "@function_compute_eq_mle_extension_n=", "eq_mle",
                  lambda n: f"EqTable m {n} (cell m (fp + 2)) (cell m (fp + 3))", close,
                  frame=False)


def nextmle(code, labels, namespace):
    """`next_mle_const(x, y, n)` (utils.py): the prefixes' `eq`, the suffixes' products of
    `x (1 - y)`, the sum of the carries between them, and the product of all. The facts are
    of extension elements at pointers the frame holds: each is rewritten to be of addresses,
    then the ones a pass goes through are put into the one that is of its arrays."""
    out = header(namespace, "NextMle", "`next_mle_const`: the successor's multilinear "
                 "extension, a function by count of coordinates", (), ["ZkGuest.Arith"])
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
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ NextMle m {n} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}  refine ⟨_, s, ?_⟩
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
    return out + f"end {namespace}.NextMle\n"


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
        at = {2: (2, 0), 3: (3, 0)}  # a cell that holds a pointer: the argument, and how far
        pos = []
        for j, f in enumerate(facts if n else []):
            if f["op"] == "add":  # a pointer, eight cells after another
                src, k = f["c"]["m"], f["res"]["m"]
                base, off = at[src]
                assert f["a"] == {"c": 8} and k not in at, (n, j)
                at[k] = (base, off + 8)
                script += (f"  have e{k} : cell m (fp + {k}) = cell m (fp + {base}) + {off + 8} := by\n"
                           f"    simpa only [e{src}, guest_code] using {x[j]}\n" if off else
                           f"  have e{k} := {x[j]}\n")
                continue
            i = 8 * len(pos)
            a, b, c = f["a"]["m"], f["b"]["m"], f["res"]["m"]
            assert f == {"op": "poseidon", "half": True, "left": None, "permute": True,
                         "a": m_(a), "b": m_(b), "res": m_(c)}, (n, j)
            assert (at[a], at[b], at[c]) == ((2, i), (3, i), (2, i + 8)), (n, j)
            rules = ", ".join(f"e{k}" for k in dict.fromkeys((a, b, c)) if at[k][1])
            script += f"  have q{j} := {x[j]}\n  rw [{rules}] at q{j}\n"
            pos.append(f"q{j}")
        if n == 0:
            assert facts == [{"op": "add", "a": {"c": 0}, "c": m_(4), "res": m_(2)}]
            close = (f"(by simpa only [guest_code, Nat.reduceMul, add_zero] using {x[0]}.symm)\n"
                     "    (fun j hj => absurd hj (Nat.not_lt_zero j))")
        else:
            assert len(pos) == n and at[4] == (2, 8 * n), n
            close = ("(by simpa only [guest_code, Nat.reduceMul] using e4)\n    "
                     + below(pos, "guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero"))
        out += f"""theorem absorb_{n} {{n d : ℕ}} {{fp : F}} (h : After permute program m n d ⟨{pc}, fp⟩) :
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ HalfAbsorbed permute m {n} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) := by
{script}  exact ⟨_, s, halfAbsorbed_of permute m {close}⟩

"""
    return out + f"end {namespace}.Absorb\n"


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
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ 2 ^ {k - 1} < (cell m (fp + 2)).val ∧ (cell m (fp + 2)).val ≤ 2 ^ {k} := by
{script}  rw [{x[4]}] at {hyp}
  exact ⟨_, s, log2_ceil_of {k - 1} {hyp} (length_cells ..) (by decide) {x[0]} {x[1]}⟩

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
            cases += f"""    · obtain ⟨d', s, hr⟩ := entry_{k} permute m s
      exact ⟨d', s, by decide, hr⟩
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
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Log2Ceil (cell m (fp + 2)) (cell m (fp + 3)) := by
  have s := sem_of_after' permute program m size_le h 7
  sem_simp at s
  sem_split_mem s with a
  have hlt := lt_of_in m hm a1m a3m a2 a0 (by decide)
  obtain ⟨k, hk, hk'⟩ : ∃ k, k < {len(fam)} ∧ cell m (fp + 3) = natToF k :=
    ⟨_, hlt, (natToF_val_self _).symm⟩
  rw [a5, a4, hk'] at s
  obtain ⟨d', s, h2, hr⟩ : ∃ d', After permute program m n d' ⟨{join}, fp⟩
      ∧ 2 ≤ k ∧ {spec("k", cells_)} := by
    interval_cases k
{cases}  replace s := sem_of_after' permute program m size_le s 1
  sem_simp at s
  sem_split s with r
  exact ⟨_, s, k, hk', h2, hk, hr⟩

"""
    return out + f"end {namespace}.Log2\n"


def commit(code, labels, namespace):
    """`parse_whir_commitment_const(fs, num_ood)` (whir.py): a root read, points sampled out
    of the domain, and the answers at them read."""
    receive_ = dict(members(labels, "@function_fs_receive_chunks_n_chunks="))
    sample_ = dict(members(labels, "@function_fs_sample_chunks_n_chunks="))
    out = header(namespace, "Commit", "`parse_whir_commitment_const`: a commitment read, a "
                 "function by count of points out of the domain", ["Receive", "Sample"])
    for k, pc in members(labels, "@function_parse_whir_commitment_const_num_ood="):
        chunks = (5 * k + 7) // 8
        one = "h32 " if chunks >= 2 else ""
        callees = {receive_[1]: ("Receive.receive_1 permute m", False),
                   receive_[chunks]: (f"Receive.receive_{chunks} permute m", False),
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
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ Committed permute m {k} (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))
        (cell m (fp + 5)) (cell m (fp + 6)) := by
{script}  exact ⟨_, s, _, _, {said[0][1]}, {said[1][1]}, {said[2][1]},
    fun i h1 h2 => by interval_cases i; exacts [{zeros}]⟩

"""
    return out + f"end {namespace}.Commit\n"


FAMILIES = {"Receive": receive, "Sample": sample, "Trailing": trailing, "Grinding": grinding,
            "Sumcheck": sumcheck, "Commit": commit, "Powers": powers, "Expand": expand,
            "Decompose": decompose, "Log2": log2, "EqMle": eqmle,
            "NextMle": nextmle}

if __name__ == "__main__":
    program, namespace, directory = sys.argv[1:4]  # then, to write some only: their names
    with open(program) as f:
        d = json.load(f)
    for name, family in FAMILIES.items():
        if len(sys.argv) > 4 and name not in sys.argv[4:]:
            continue
        with open(f"{directory}/Gen{name}.lean", "w") as f:
            f.write(family(d["code"], d["labels"], namespace))
