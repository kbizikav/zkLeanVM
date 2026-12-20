#!/usr/bin/env python3
"""Writes a compiled program as a Lean term, for the proofs about what its executions do.

  python3 tools/gen_program.py PROGRAM.json Namespace > LeanVM/Guest/Namespace/Code.lean
  python3 tools/gen_program.py PROGRAM.json Guest.Node --chunks Guest/Node [--holes CAPS.json]

PROGRAM.json is what the Rust test `dump_program_for_lean` writes (leanvm/crates/lean_prover/
src/test_zkvm.rs): the instructions, as `exec.json` has them and `cli/VmCheck.lean` reads them,
and the labels with their program counters. The term is `program : LeanVMStatement.Program`; each
function's label gives `pc_<name> : Nat`. A proof reads the code through the simp set
`guest_code`, without unfolding the program: a lemma `code_<pc>` for each instruction, and
`val_<pc>` for each label, a jump's or a return's target being a field element.

With `--chunks DIR`, for a program of a real size (a lemma by instruction would be too many): the
instructions in chunks of 256 (`c0`, `c1`, ...) over the files `DIR/Code<k>.lean`, and
`DIR/Code.lean` with the program as their concatenation (`Guest.ofChunks`) and `code_at`, by
which the simproc `Guest.readCode` reads an instruction from its chunk. The second argument is
then the whole namespace, the modules' prefix too.

With `--holes CAPS.json` too, the constants of CAPS.json are parameters of the program: CAPS.json
names vectors of constants (`{"half": [[...], [...]], "pair": [...]}`), each of which the program
holds once. `Code.lean` then has `Caps`, a structure of such vectors, and `program (k : Caps)`,
whose instruction at each of those constants (`holes k`) is the chunk's with `k`'s constant
(`Guest.withHoles`); `Compiled.lean` has `compiled : Caps`, the ones of CAPS.json. The chunks
hold 0 there, so that two programs that differ only in these constants have the same `Code*.lean`
files. The simproc `Guest.readHole` reads the instructions of `program k`.
"""
import json
import re
import sys


def mem_or_constant(j):
    return f"(.constant {j['c']})" if "c" in j else f"(.memoryAfterFp {j['m']})"


def operand(j):
    if "c" in j:
        return f"(.constant {j['c']})"
    return f"(.fpRelative {j['fp']})" if "fp" in j else f"(.memoryAfterFp {j['m']})"


def precompile_args(a, b):
    if "fp" in a and "fp" in b:
        return f"(.fpRelative {a['fp']} {b['fp']})"
    assert "fp" not in a and "fp" not in b, "a precompile with one argument relative to fp"
    return f"(.values {mem_or_constant(a)} {mem_or_constant(b)})"


def boolean(b):
    return "true" if b else "false"


def instruction(j):
    op = j["op"]
    if op in ("add", "mul"):
        return f".computation .{op} {mem_or_constant(j['a'])} {operand(j['c'])} {mem_or_constant(j['res'])}"
    if op == "deref":
        return f".deref {j['s0']} {j['s1']} {operand(j['res'])}"
    if op == "jump":
        return f".jump {mem_or_constant(j['cond'])} {mem_or_constant(j['dest'])} {operand(j['fp'])}"
    args = precompile_args(j["a"], j["b"])
    if op == "poseidon":
        left = "none" if j["left"] is None else f"(some {j['left']})"
        return f".poseidon16 {args} {operand(j['res'])} {boolean(j['half'])} {left} {boolean(j['permute'])}"
    assert op == "ext", op
    kind = {"add": ".add", "dot": ".dotProduct", "eq": ".eq"}[j["kind"]]
    return f".extensionOp {args} {operand(j['res'])} {j['size']} {kind} {boolean(j['be'])}"


CHUNK, PER_FILE = 256, 32


def constants(x):
    """The constant operands of an instruction, as the dicts that hold them."""
    if isinstance(x, dict):
        if "c" in x and isinstance(x["c"], int) and len(x) == 1:
            yield x
        for v in x.values():
            yield from constants(v)


def holes(code, caps):
    """For each constant of `caps`, the program counter of the one instruction that holds it,
    with the instruction holding `k`'s constant, and the code with 0 there."""
    found = {}
    for pc, j in enumerate(code):
        for x in constants(j):
            found.setdefault(x["c"], []).append((pc, x))
    patched = json.loads(json.dumps(code))
    out = []

    def walk(name, v, idx):
        if isinstance(v, list):
            for i, w in enumerate(v):
                walk(name, w, idx + [i])
            return
        at = found.get(v, [])
        assert len(at) == 1, f"{name}{idx} = {v} is held {len(at)} times"
        pc = at[0][0]
        expr = f"(k.{name} {' '.join(map(str, idx))})"
        j = json.loads(json.dumps(code[pc]))
        hits = [x for x in constants(j) if x["c"] == v]
        hits[0]["c"] = expr
        out.append((pc, instruction(j)))
        for x in constants(patched[pc]):
            if x["c"] == v:
                x["c"] = 0
    for name, v in caps.items():
        walk(name, v, [])
    assert len({pc for pc, _ in out}) == len(out), "two constants of one instruction"
    return sorted(out), patched


def shape(v):
    return [len(v)] + shape(v[0]) if isinstance(v, list) else []


def vector(v):
    return f"![{', '.join(vector(w) for w in v)}]" if isinstance(v, list) else str(v)


def chunked(program, namespace, out, caps=None):
    code = program["code"]
    assert len(code) % CHUNK == 0, "a program's size is a power of two, at least 256"
    hs = None
    if caps is not None:
        hs, code = holes(code, caps)
    n_chunks = len(code) // CHUNK
    files = range(0, n_chunks, PER_FILE)
    for k, lo in enumerate(files):
        with open(f"{out}/Code{k}.lean", "w") as f:
            f.write("module\n\npublic import LeanVMStatement.Vm\n\n@[expose] public section\n\n"
                    "/-! Generated by `tools/gen_program.py --chunks`: a compiled program's "
                    "instructions. -/\n\n"
                    f"namespace {namespace}\n\nopen LeanVMStatement\n\n")
            for j in range(lo, min(lo + PER_FILE, n_chunks)):
                body = ",\n".join(f"  {instruction(i)}" for i in code[CHUNK * j:CHUNK * (j + 1)])
                f.write(f"def c{j} : Array Instruction := #[\n{body}]\n\n")
            f.write(f"end {namespace}\n")
    names = ", ".join(f"c{j}" for j in range(n_chunks))
    pcs = "\n".join(
        f"def pc_{m.group(1)} : Nat := {pc}"
        for label, pc in program["labels"] if (m := re.fullmatch(r"@function_(\w+)", label)))
    head = ("module\n\n" + "".join(f"public import {namespace}.Code{k}\n" for k in range(len(files)))
            + f"public import LeanVM.Guest.{'Holes' if hs else 'Chunks'}\n\n@[expose] public section\n\n"
            "/-! Generated by `tools/gen_program.py --chunks`: a compiled program, of its chunks. -/\n\n"
            f"namespace {namespace}\n\nopen LeanVMStatement LeanVM.Guest\n\n"
            f"def chunks : List (Array Instruction) := [{names}]\n\n"
            "theorem sizes : chunks.all (·.size == 256) = true := by decide +kernel\n\n")
    tail = f"\n\n{pcs}\n\nend {namespace}\n"
    with open(f"{out}/Code.lean", "w") as f:
        if hs is None:
            f.write(head +
                "-- Opaque, to the kernel too: nothing but `program_eq` unfolds the program, or a\n"
                "-- check by reduction would run through its instructions.\n"
                "opaque programSpec : {p : Program // p = ofChunks chunks} := ⟨_, rfl⟩\n\n"
                "def program : Program := programSpec.1\n\n"
                "theorem program_eq : program = ofChunks chunks := programSpec.2\n\n"
                "theorem code_at (n : ℕ) (x : Instruction) (h : look chunks n = some x) :\n"
                "    program.code[n]? = some x := program_eq ▸ ofChunks_get sizes n x h\n\n"
                f"theorem size_eq : program.code.size = {len(code)} :=\n"
                "  program_eq ▸ (ofChunks_size sizes).trans (by decide +kernel)\n\n"
                f"@[guest_code] theorem endingPc_eq : program.endingPc = {len(code) - 1} := by\n"
                f"  rw [Program.endingPc, size_eq]" + tail)
            return
        fields = "\n".join(
            f"  {name} : {' → '.join(f'Fin {n}' for n in shape(v))} → F" for name, v in caps.items())
        compiled = ", ".join(f"{name} := {vector(v)}" for name, v in caps.items())
        holes_list = ",\n".join(f"  ({pc}, {x})" for pc, x in hs)
        f.write(head +
            "/-- The constants that the compiler took from other programs: the program's\n"
            "instructions that hold them are parameters (`holes`). -/\n"
            f"structure Caps where\n{fields}\n\n"
            "/-- The instructions that hold the constants of `k`, by program counter. -/\n"
            f"def holes (k : Caps) : List (ℕ × Instruction) := [\n{holes_list}]\n\n"
            "-- Opaque, to the kernel too: nothing but `program_eq` unfolds the program, or a\n"
            "-- check by reduction would run through its instructions.\n"
            "opaque programSpec : {p : Caps → Program //\n"
            "    ∀ k, p k = ⟨withHoles (ofChunks chunks).code (holes k)⟩} := ⟨_, fun _ => rfl⟩\n\n"
            "/-- The program, with the constants of `k`. -/\n"
            "def program (k : Caps) : Program := programSpec.1 k\n\n"
            "theorem program_eq (k : Caps) :\n"
            "    program k = ⟨withHoles (ofChunks chunks).code (holes k)⟩ := programSpec.2 k\n\n"
            "theorem code_at (k : Caps) (n : ℕ) (x : Instruction) (h : look chunks n = some x)\n"
            "    (hn : (holes k).lookup n = none) : (program k).code[n]? = some x :=\n"
            "  withHoles_code_at (program_eq k) sizes n x h hn\n\n"
            "theorem hole_at (k : Caps) (n : ℕ) (x : Instruction)\n"
            "    (hn : Nat.blt n (256 * chunks.length) = true) (h : (holes k).lookup n = some x) :\n"
            "    (program k).code[n]? = some x :=\n"
            "  withHoles_hole_at (program_eq k) sizes n x hn h\n\n"
            f"theorem size_eq (k : Caps) : (program k).code.size = {len(code)} :=\n"
            "  (withHoles_code_size (program_eq k) sizes).trans (by decide +kernel)\n\n"
            f"@[guest_code] theorem endingPc_eq (k : Caps) : (program k).endingPc = {len(code) - 1} := by\n"
            f"  rw [Program.endingPc, size_eq]" + tail)
    with open(f"{out}/Compiled.lean", "w") as f:
        f.write(f"module\n\npublic import {namespace}.Code\n\n@[expose] public section\n\n"
                "/-! Generated by `tools/gen_program.py --chunks --holes`: the constants of the "
                "program as it was compiled, apart\nfrom `Code.lean`, which is the same for any. -/\n\n"
                f"namespace {namespace}\n\nopen LeanVMStatement\n\n"
                "/-- The constants of the program as it was compiled. -/\n"
                f"def compiled : Caps := {{ {compiled} }}\n\nend {namespace}\n")


def main():
    program, namespace = json.load(open(sys.argv[1])), sys.argv[2]
    if len(sys.argv) > 3:
        assert sys.argv[3] == "--chunks"
        caps = None
        if len(sys.argv) > 5:
            assert sys.argv[5] == "--holes"
            caps = json.load(open(sys.argv[6]))
        return chunked(program, namespace, sys.argv[4], caps)
    print("module\n\npublic import LeanVMStatement.Vm\npublic import LeanVM.Guest.Attr\n\n"
          "@[expose] public section\n")
    print(f"/-! Generated by `tools/gen_program.py`: a compiled program's instructions. -/\n")
    print(f"namespace LeanVM.Guest.{namespace}\n\nopen LeanVMStatement\n")
    print("def program : Program := ⟨#[")
    print(",\n".join(f"  /- {pc} -/ {instruction(j)}" for pc, j in enumerate(program["code"])))
    print("]⟩\n")
    code = program["code"]
    print(f"theorem size_eq : program.code.size = {len(code)} := by decide +kernel\n")
    print(f"@[guest_code] theorem endingPc_eq : program.endingPc = {len(code) - 1} := by "
          "decide +kernel\n")
    for pc, j in enumerate(code):
        print(f"@[guest_code] theorem code_{pc} : program.code[{pc}]? = some ({instruction(j)}) "
              ":= by\n  decide +kernel")
    print()
    for pc in sorted({pc for _, pc in program["labels"]}):
        print(f"@[guest_code] theorem val_{pc} : ({pc} : F).val = {pc} := by decide +kernel")
    print("\n-- Nothing but the lemmas above reads the instructions: unfolded, the program is a term "
          "too large\n-- for the elaborator's reduction.")
    print("attribute [irreducible] program\n")
    for label, pc in program["labels"]:
        m = re.fullmatch(r"@function_(\w+)", label)
        if m:
            print(f"def pc_{m.group(1)} : Nat := {pc}")
    print(f"\nend LeanVM.Guest.{namespace}")


if __name__ == "__main__":
    main()
