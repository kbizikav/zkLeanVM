"""Regression cases for the Solidity front end. Run after building ZkSolidity."""

from __future__ import annotations

import copy
import subprocess
import sys
import unittest
from dataclasses import replace
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "tools"))
from gen_solidity import execution, sampler
from solidity_ast import Deployment, Function, nodes
from solidity_inputs import inputs
from solidity_merkle import stride
from solidity_linear import mds
from solidity_layout import layout
from solidity_statements import statements
from solidity_whir import base_eq, begin
from solidity_wire import claims, declaration


class ExtractionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.deploy = Deployment.load(BASE.parent / "verifier")

    def variant(self, name: str) -> tuple[Deployment, Function]:
        fn = self.deploy.functions[name]
        changed = replace(fn, ast=copy.deepcopy(fn.ast))
        return replace(self.deploy, functions={**self.deploy.functions, name: changed}), changed

    def test_transcript_order(self) -> None:
        d, f = self.variant("LeanVmWhir.initializeThreeCommitments")
        f.body[4], f.body[5] = f.body[5], f.body[4]
        read = "let cross ← readExtension 6"
        grind = "grinding hash work"
        original = begin(self.deploy)
        changed = begin(d)
        self.assertLess(original.index(read), original.index(grind))
        self.assertLess(changed.index(grind), changed.index(read))

    def test_unrecognized_state_update(self) -> None:
        d, f = self.variant("LeanVmWhir.initializeThreeCommitments")
        f = replace(f, source=f.source.replace(b"initial.theta =", b"initial.delta ="))
        d.functions[f.name] = f
        with self.assertRaisesRegex(ValueError, "unexpected transcript operation"):
            begin(d)

    def test_rejection_limit(self) -> None:
        d, f = self.variant("KeccakChallenger.sampleExt5Packed")
        limit, = (n for n in nodes(f.body) if n.get("value") == "0x100000")
        limit["value"] = "0x100001"
        self.assertIn("0x100001", sampler(d))
        self.assertIn("0x100000", sampler(self.deploy))

    def test_interleaved_memory(self) -> None:
        d, f = self.variant("LeanVmGroupedExecution.buildStatements")
        first = f.body[7]["body"]["statements"][4]["trueBody"]["statements"]
        selector = first[1]["body"]["statements"][1]["expression"]["rightHandSide"]
        selector["leftExpression"]["value"] = "7"
        self.assertIn("(7 + j, c.2.getD (2*j+1) 0)", statements(d))

    def test_shift_count(self) -> None:
        d, f = self.variant("LeanVmGroupedLogUp.shifts")
        width, = (n for n in nodes(f.body) if n.get("value") == "13")
        width["value"] = "12"
        self.assertIn("if table = 1 then 12 else 0", layout(d))

    def test_mds_scratch_offset(self) -> None:
        d, f = self.variant("LeanVmAirLinear.fullRoundPair")
        distance, = (n for n in nodes(f.body) if n.get("value") == "320")
        distance["value"] = "64"
        self.assertIn("36 * t (i + 2)", mds(d))
        self.assertIn("36 * t (i + 10)", mds(self.deploy))

    def test_pair_exponent(self) -> None:
        d, f = self.variant("LeanVmWhirArithmetic.evaluateBaseEqFrom")
        d.functions[f.name] = replace(f, source=f.source.replace(
            b"mulmod(x2, cur, M)", b"mulmod(x2, x2 , M)"))
        with self.assertRaisesRegex(ValueError, "cubic"):
            base_eq(d)

    def test_public_memory_order(self) -> None:
        d, f = self.variant("LeanVmExecutionClaims.publicNodeInfo")
        copies = f.body[6]["statements"]
        copies[0], copies[2] = copies[2], copies[0]
        self.assertIn("flattenClaim b.spark ++ p.liftedCapacity ++ flattenClaim b.lift", inputs(d))

    def test_wrong_limb(self) -> None:
        d, f = self.variant("LeanVmTwoCommitmentExecution.appendExtension")
        d.functions[f.name] = replace(f, source=f.source.replace(b"shr(160,", b"shr(128,"))
        with self.assertRaisesRegex(ValueError, "shr"):
            inputs(d)

    def test_wrong_claim_slot(self) -> None:
        d, f = self.variant("LeanVmGroupedExecution.claim")
        d.functions[f.name] = replace(f, source=f.source.replace(
            b"claims.values[kind]", b"claims.values[i   ]"))
        with self.assertRaisesRegex(ValueError, "indexed by kind"):
            execution(d)

    def test_wrong_sibling_column(self) -> None:
        d, f = self.variant("LeanVmMerkle._openCanonicalThree")
        d.functions[f.name] = replace(f, source=f.source.replace(
            b"add(lastCursor, treeBytes2)", b"add(lastCursor, treeBytes )"))
        with self.assertRaisesRegex(ValueError, "hash order"):
            stride(d)

    def test_kernel_detects_shifted_field(self) -> None:
        d, f = self.variant("LeanVmGroupedTerminalVerifier.claimProof")
        pos, = (n for n in nodes(f.body[2]["AST"])
                if n["nodeType"] == "YulLiteral" and n["value"] == "0x2c0")
        pos["value"] = "0x2e0"
        wire, paths = claims(d)
        original, reads = claims(self.deploy)
        self.assertEqual(original, wire)
        self.assertNotEqual(reads, paths)
        code = "import ZkSolidity.Interchange\nopen ZkSolidity.Wire\n"
        code += declaration("changed", "List Path", paths)
        code += "\nexample : correct reply changed = false := by decide +kernel\n"
        subprocess.run(["lake", "env", "lean", "--stdin"], cwd=BASE, input=code,
                       text=True, check=True, timeout=90)


if __name__ == "__main__":
    unittest.main()
