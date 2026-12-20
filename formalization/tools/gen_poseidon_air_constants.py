#!/usr/bin/env python3
"""Writes LeanVMStatement/Verifier/PoseidonAirConstants.lean: the Poseidon table's AIR constants.

  python3 tools/gen_poseidon_air_constants.py

The AIR computes the partial rounds with the MDS matrix factored into sparse matrices (Appendix B
of eprint 2019/458). The factors are derived from the round constants and the MDS matrix: by the
Rust at run time (`precomputed`, leanvm/crates/backend/koala-bear/src/poseidon1_koalabear_16.rs),
and here by the Python reference (leanvm/crates/lean_prover/python-verifier/primitives.py).
"""
import pathlib
import sys

root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "leanvm/crates/lean_prover/python-verifier"))
import primitives as p  # noqa: E402


def value(x):
    return int(getattr(x, "value", x))


def matrix(name, rows):
    body = ",\n".join("  [" + ", ".join(str(value(x)) for x in row) + "]" for row in rows)
    return f"def {name} : List (List Nat) := [\n{body}\n]\n"


def vector(name, row):
    return f"def {name} : List Nat := [" + ", ".join(str(value(x)) for x in row) + "]\n"


out = [
    "module",
    "",
    "@[expose] public section",
    "",
    "/-!",
    "# The Poseidon table's AIR constants",
    "",
    "Written by `tools/gen_poseidon_air_constants.py`: the partial rounds' sparse factors of the MDS",
    "matrix and the round constants carried through them. Not to be edited.",
    "-/",
    "",
    "namespace LeanVMStatement.Verifier.PoseidonAir",
    "",
    matrix("sparseMI", p.POSEIDON_AIR_SPARSE_M_I),
    matrix("sparseFirstRow", p.POSEIDON_AIR_SPARSE_FIRST_ROW),
    matrix("sparseV", p.POSEIDON_AIR_SPARSE_V),
    vector("sparseFirstRoundConstants", p.POSEIDON_AIR_SPARSE_FIRST_RC),
    vector("sparseScalarRoundConstants", p.POSEIDON_AIR_SPARSE_SCALAR_RC),
    "end LeanVMStatement.Verifier.PoseidonAir",
    "",
]
(root / "formalization/LeanVMStatement/Verifier/PoseidonAirConstants.lean").write_text("\n".join(out))
