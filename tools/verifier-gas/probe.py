"""Copy the verifier project and insert gasleft() probes described by a spec, then print per-label gas.

usage: probe.py <project> <workdir> <spec.py>
spec.py defines PROBES = [(file, function, anchor, label, key_expr_or_None), ...]; a probe goes
immediately before `anchor` inside `function`. key_expr is a Solidity uint expression logged with the label.
Gas is counted between consecutive probes of the same contract, so the output has one block per contract.
"""
import re, runpy, shutil, subprocess, sys
from pathlib import Path

proj, work, spec = Path(sys.argv[1]), Path(sys.argv[2]), runpy.run_path(sys.argv[3])
if work.exists(): shutil.rmtree(work)
shutil.copytree(proj, work, ignore=shutil.ignore_patterns("out", "cache"), symlinks=True)
(work / "src/GasProbe.sol").write_text('''// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { console2 } from "forge-std/console2.sol";
library GasProbe {
    function mark(string memory label, uint256 key) internal view {
        console2.log(label, key, gasleft(), address(this));
    }
    /// The free memory pointer, usable as a key expression: memory in use at the mark.
    function free() internal pure returns (uint256 pointer) {
        assembly ("memory-safe") { pointer := mload(0x40) }
    }
}
''')
for f in list((work / "src").rglob("*.sol")) + list((work / "test").rglob("*.sol")):
    if f.name == "GasProbe.sol": continue
    t = re.sub(r"\bpure\b", "view", f.read_text())
    if f.is_relative_to(work / "src"):
        up = "../" * (len(f.relative_to(work / "src").parts) - 1) or "./"
        t = t.replace("pragma solidity ^0.8.39;", 'pragma solidity ^0.8.39;\nimport { GasProbe } from "%sGasProbe.sol";' % up, 1)
    f.write_text(t)
for file, fn, anchor, label, key in spec["PROBES"]:
    f = work / file; s = f.read_text()
    a = s.index("    function " + fn + "("); b = s.find("\n    function ", a + 1); b = b if b != -1 else len(s)
    body = s[a:b]
    assert body.count(anchor) == 1, (fn, anchor, body.count(anchor))
    f.write_text(s[:a] + body.replace(anchor, 'GasProbe.mark("%s", %s);\n        %s' % (label, key or "0", anchor)) + s[b:])
test: subprocess.CompletedProcess[str] = subprocess.run(
    ["forge", "test", "--offline", "--threads", "1", "--code-size-limit", "1048576",
     "--match-test", spec.get("TEST", "testCompleteGroupedTerminal"), "-vv"],
    cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
)
out: str = test.stdout
if test.returncode:
    sys.exit(out[-3000:])
rows = [m.groups() for m in (re.match(r"\s+(\S.*?)\s+(\d+)\s+(\d{6,})\s+(0x[0-9a-fA-F]{40})$", l) for l in out.splitlines()) if m]
if not rows:
    sys.exit(out[-3000:] or "forge test produced no probe results")
contracts = {}
for lab, key, gas, address in rows: contracts.setdefault(address, []).append((lab, int(key), int(gas)))
for address, marks in contracts.items():
    agg = {}
    for (_, _, g0), (lab, key, g1) in zip(marks, marks[1:]):
        agg[(lab, key)] = agg.get((lab, key), 0) + g0 - g1
    print(f"contract at {address}, entered at '{marks[0][0]}' [{marks[0][1]}]")
    for (lab, key), g in agg.items():
        print(f"{g:>10,}  {lab} [{key}]")
    print(f"{marks[0][2] - marks[-1][2]:>10,}  total between its first and last probe")
