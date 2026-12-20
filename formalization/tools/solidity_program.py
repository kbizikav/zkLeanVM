"""Specialize the ABI reader to the deploy profile's Program and Proof structs."""

from __future__ import annotations

import re

from solidity_ast import Deployment, check

PROGRAM = "LeanVmGroupedTerminalVerifier.Program"
PROOF = "LeanVmGroupedTerminalVerifier.Proof"
TYPES = {
    "LeanVmWhir.Round": "Round",
    "LeanVmWhir.Config": "Schedule",
    "LeanVmTwoCommitmentExecution.Config": "Root",
    "LeanVmTwoCommitmentExecution.TwoCommitmentConfig": "FixedPrograms",
    PROGRAM: "Program",
}
FIELD_INPUTS = {"generator", "capacity", "liftedCapacity", "expectedSecondaryRoot"}
EXTENSIONS = {"secondaryStatementPointPrefixes", "executionBytecodePointPrefix"}


def abi_shapes(d: Deployment) -> tuple[str, str]:
    declarations, readers = [], []
    widths: dict[str, int] = {}
    for contract, name in {**TYPES, PROOF: "RawProof"}.items():
        slot = 0
        fields, loads = [], []
        fn = "proofAt" if contract == PROOF else name[0].lower() + name[1:] + "At"
        for member in d.layouts[contract]:
            ty, field = member.rsplit(" ", 1)
            width = 1
            pos = f"data p {slot}"
            if ty == "bytes":
                lean, load = "List UInt8", f"bytesAt {pos}"
            elif ty == "uint256":
                lean, load = "Nat", f"word {pos}"
            elif ty == "uint256[]":
                lean, load = "List Nat", f"arrayAt {pos}"
            elif m := re.fullmatch(r"uint256\[(\d+)\]", ty):
                width = int(m[1])
                lean, load = "List Nat", f"words {pos} {width}"
            else:
                base = ty.removeprefix("struct ").removesuffix("[]")
                lean = TYPES[base]
                sub = lean[0].lower() + lean[1:] + "At"
                if ty.endswith("[]"):
                    check(lean == "Round", "expected WHIR rounds")
                    lean, load = "List Round", f"roundsAt data (← offset {pos})"
                elif lean == "Round":
                    width = widths[base]
                    load = f"{sub} data (p + 32 * {slot})"
                else:
                    load = f"{sub} data (← offset {pos})"
            if field in FIELD_INPUTS:
                if lean == "Nat":
                    lean, load = "F", f"Codec.field (← {load})"
                else:
                    lean, load = "List F", f"(← {load}).mapM Codec.field"
            if field in EXTENSIONS:
                lean, load = "List EF", f"(← {load}).mapM Codec.unpack"
            fields.append(f"  {field} : {lean}")
            loads.append(f"    {field} := ← {load}")
            slot += width
        widths[contract] = slot
        if contract != PROOF:
            declarations.append("\n".join([f"structure {name} where", *fields, "  deriving DecidableEq"]))
        result = name if contract == PROOF else "Abi." + name
        readers.append("\n".join([
            f"def {fn} (data : ByteArray) (p : Nat) : Option {result} := do", "  pure {", *loads]) + " }")
        if name == "Round":
            readers.append(f"""def roundsAt (data : ByteArray) (p : Nat) : Option (List Abi.Round) := do
  let count ← word data p 0
  guard (p + 32 * (1 + {slot} * count) ≤ data.size)
  (List.range count).mapM fun i => roundAt data (p + 32 * (1 + {slot} * i))""")
    return "\n\n".join(declarations), "\n\n".join(readers)
