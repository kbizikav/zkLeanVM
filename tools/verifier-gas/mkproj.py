"""Copy the import closure of the grouped terminal verifier test into a standalone Foundry project."""
import os, re, shutil, sys
from pathlib import Path

up, dst = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
roots = ["test/LeanVmGroupedTerminal_KeccakPow28T6.t.sol"]
seen, todo = set(), [up / r for r in roots]
while todo:
    f = todo.pop()
    if f in seen: continue
    seen.add(f)
    for imp in re.findall(r'^\s*(?:import\s+"|\}\s*from\s+"|import\s+\{[^}]*\}\s+from\s+")([^"]+)"', f.read_text(), re.M):
        if imp.startswith("."):
            todo.append((f.parent / imp).resolve())
if dst.exists(): shutil.rmtree(dst)
for f in sorted(seen):
    out = dst / f.relative_to(up); out.parent.mkdir(parents=True, exist_ok=True); shutil.copy(f, out)
for name in ("foundry.toml", "remappings.txt"):
    shutil.copy(up / name, dst / name)
fx = "testdata/leanvm_terminal/GroupedLogupKeccakPow28T6"
(dst / fx).mkdir(parents=True)
for name in ("program.abi", "proof.abi", "calldata.bin"):
    shutil.copy(up / fx / name, dst / fx / name)
os.symlink(up / "lib", dst / "lib")
print(len(seen), "files ->", dst)
