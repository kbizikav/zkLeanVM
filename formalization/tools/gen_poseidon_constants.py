#!/usr/bin/env python3
"""Writes LeanVMStatement/PoseidonConstants.lean from the Rust's round constants.

  python3 -I tools/gen_poseidon_constants.py

Reads `POSEIDON1_RC` in leanvm/crates/backend/koala-bear/src/poseidon1_koalabear_16.rs: 28 rounds
(4 full, 20 partial, 4 full) of 16 constants.
"""
import pathlib
import re

root = pathlib.Path(__file__).resolve().parents[2]
source = (root / "leanvm/crates/backend/koala-bear/src/poseidon1_koalabear_16.rs").read_text()
body = source.split("const POSEIDON1_RC:", 1)[1].split("KoalaBear::new_2d_array([", 1)[1].split("]);", 1)[0]
constants = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", body)]
assert len(constants) == 28 * 16, len(constants)
assert all(c < 2130706433 for c in constants)

lines = [
    "module",
    "",
    "@[expose] public section",
    "",
    "/-!",
    "# Poseidon1's round constants",
    "",
    "Written by `tools/gen_poseidon_constants.py` from `POSEIDON1_RC`",
    "(`leanvm/crates/backend/koala-bear/src/poseidon1_koalabear_16.rs`): 28 rounds of 16 constants,",
    "round `r`'s at `16 r, ..., 16 r + 15`. Not to be edited.",
    "-/",
    "",
    "namespace LeanVMStatement.Poseidon",
    "",
    "def roundConstants : Array Nat := #[",
]
for r in range(28):
    row = ", ".join(str(c) for c in constants[16 * r : 16 * r + 16])
    lines.append(f"  {row}{',' if r < 27 else ''}")
lines += ["]", "", "end LeanVMStatement.Poseidon", ""]
(root / "formalization/LeanVMStatement/PoseidonConstants.lean").write_text("\n".join(lines))
