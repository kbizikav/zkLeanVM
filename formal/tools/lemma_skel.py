#!/usr/bin/env python3
"""The statements of the lemmas that `gen_guest.py`'s `fn` and `loop` end with, from Lean itself.

A lemma written by hand is given every fact a run leaves, in order. To write one:

  PROBE=1 python3 -I tools/gen_guest.py <program.json> ZkGuest.Node <scratch dir> <Family>
  lake env lean <scratch dir>/Gen<Family>.lean > out.txt     (it fails: the lemmas are not there)
  python3 tools/lemma_skel.py <scratch dir>/Gen<Family>.lean out.txt [part of a lemma's name]

prints each lemma's arguments with their types, as Lean states them where the lemma is used
(a probe traces the state there). A lemma after one that is missing is not reached: write the
first, and probe again.

  python3 tools/lemma_skel.py --unused <file.lean> out.txt

replaces by `_` the arguments that Lean's check of the file (`out.txt`) says are not used.
"""
import re
import sys


def states(out):
    """The traced states in order, each the types of its hypotheses by name."""
    found, cur, skip = [], [], False
    for line in out.splitlines():
        if skip:  # (the goal an error prints is not a traced state)
            skip = not line.startswith("⊢")
            continue
        if line.startswith("case ") or re.match(r"^\S+: (error|warning)", line):
            cur, skip = [], line.endswith("error: unsolved goals")
            continue
        cur.append(line)
        if line.startswith("⊢"):
            found.append(cur)
            cur = []
    for state in found:
        types, names = {}, None
        for line in state:
            m = re.match(r"^([^\s:⊢][^:]*?) :\s*(.*)$", line)
            if m:
                names = m.group(1).split()
                types.update((n, m.group(2)) for n in names)
            elif line.startswith(" ") and names:
                for n in names:
                    types[n] += " " + line.strip()
            else:
                names = None
        yield types


def skeletons(probe, out, only):
    uses = open(probe).read().split("  trace_state\n")[1:]
    for use, types in zip(uses, states(open(out).read())):
        m = re.search(r"([A-Z][\w.]*\.(?:of\w*|exit_\w+|body_\w+|met\d*_\w+|index\w*|asks\w*))\s"
                      r"((?:\s*(?:[\w'.]+|\([^()]*\)))+)", use)
        if m is None or only not in m.group(1):  # (not a lemma's use: a table's own index)
            continue
        print(f"theorem {m.group(1)}")
        for a in re.findall(r"[\w'.]+|\([^()]*\)", m.group(2)):
            if a in types and a not in ("permute", "m"):
                print(f"    ({a} : {types[a]})")
            elif a.startswith("("):
                print(f"    {a}")
        print()


def unused(path, out):
    lines = open(path).read().split("\n")
    at = [(int(m.group(1)), int(m.group(2)), m.group(3)) for m in re.finditer(
        r":(\d+):(\d+): warning: (?:unused variable|Variable name) `([^`]+)`", open(out).read())]
    for line, col, name in sorted(at, reverse=True):
        text = lines[line - 1]
        assert text[col:col + len(name)] == name, (line, col, name)
        lines[line - 1] = text[:col] + "_" + text[col + len(name):]
    open(path, "w").write("\n".join(lines))
    print(len(at), "replaced")


def post(skel, lemma, nhyps, *subs):
    """What a part of a function leaves, from the skeleton of what is known where it ends (as
    `skeletons` prints it, by the name `{lemma}.of`): `{lemma}.Post`, that, as it is. The
    first `nhyps` are the theorem's own. `subs`: `old=new`, for what the generated file names
    that this one cannot."""
    block = open(skel).read().split(f"theorem {lemma}.of\n")[1].split("\ntheorem ")[0]
    block = block.replace("↑(", "EF.ofBase (")  # (a base element, where one of the extension is)
    for sub in subs:
        block = block.replace(*sub.split("=", 1))
    binders = [(n, t.strip()) for n, t in re.findall(r"^    \((\S+) :(.*)\)$", block, re.M)
               if "After permute program" not in t]
    hyps, facts = binders[:int(nhyps)], binders[int(nhyps):]
    said = "".join(f"∃ {n},\n    " if t == "ℕ" else f"{t}\n    ∧ " for n, t in facts)
    said = said[:-len("\n    ∧ ")]
    perm = "permute" if "permute" in said else "_"
    deep = "set_option maxRecDepth 8192 in\n" if len(facts) > 150 else ""  # (a long one)
    # (what an opening leaves is the program's to say, by its parameters: `opened`)
    more = " (opened : F → Prop)" if re.search(r"\bopened\b", said) else ""
    print(f"""namespace {lemma}

{deep}/-- What the run knows where the part ends. -/
def Post ({perm} : List F → List F) (m : Memory){more} (fp : F) : Prop :=
    {said}

end {lemma}""")


if __name__ == "__main__":
    if sys.argv[1] == "--unused":
        unused(*sys.argv[2:4])
    elif sys.argv[1] == "--post":
        post(*sys.argv[2:])
    else:
        skeletons(sys.argv[1], sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else "")
