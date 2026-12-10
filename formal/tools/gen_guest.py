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


def header(namespace, family, doc, uses=()):
    """A family's file, to its first theorem; `uses` are the families its proofs call."""
    imports = "".join(f"public import {namespace}.Gen{u}\n" for u in uses)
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


def run(code, pc):
    """The run of a function whose branches are tests that fail on one side, up to its return:
    the instructions executed, each a `fact` (it leaves one), a `goto`, a `test` (it passes by
    its jump, the other side being an `assert False` after so many jumps) or the `ret`: the
    jump to an address read from the memory, which ends it."""
    out = []
    while True:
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


def read(path, callees=None, said=None, chunk=48):
    """The Lean that reads a run from `h : After ..`, some steps at a time, down to
    `s : After ..` at the return, and the names it gives the facts, in order. A call is read
    by its function's theorem (`callees`: by address, the term and whether it gives a count of
    steps to take apart), and what that says is named in `said`: (the call's place in the run,
    the name)."""
    out, names, where, hyp, i, j = "", [], {}, "h", 0, 0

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
        out += f"  have s := sem_of_after' permute program m size_le {hyp} {end - i}\n"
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
            out += f"  obtain ⟨{'_, ' if counted else ''}s, k{j}⟩ := {term} s\n"
            out += f"  rw [{wrote[0]}, {wrote[1]}] at s\n"
            said.append((stop, f"k{j}"))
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


FAMILIES = {"Receive": receive, "Sample": sample, "Trailing": trailing, "Grinding": grinding}

if __name__ == "__main__":
    program, namespace, directory = sys.argv[1:4]  # then, to write some only: their names
    with open(program) as f:
        d = json.load(f)
    for name, family in FAMILIES.items():
        if len(sys.argv) > 4 and name not in sys.argv[4:]:
            continue
        with open(f"{directory}/Gen{name}.lean", "w") as f:
            f.write(family(d["code"], d["labels"], namespace))
