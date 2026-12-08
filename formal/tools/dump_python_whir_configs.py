#!/usr/bin/env python3
"""Writes the Python reference's WHIR parameter table as JSON, for `lake exe verify-check`.

  python3 tools/dump_python_whir_configs.py OUT.json

The table is the default configuration's (folding 9 then 5, 8 variables sent, first domain
reduction 5): `WHIR_CONFIGS`, leanvm/crates/lean_prover/python-verifier/verifier.py.
"""
import json
import pathlib
import sys

root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "leanvm/crates/lean_prover/python-verifier"))
import verifier as v  # noqa: E402

configs = [
    {
        "log_inv_rate": c["log_inv_rate"],
        "num_variables": c["num_variables"],
        "commitment_ood_samples": c["commitment_ood_samples"],
        "first_folding_factor": v.WHIR_INITIAL_FOLDING_FACTOR,
        "subsequent_folding_factor": v.WHIR_SUBSEQUENT_FOLDING_FACTOR,
        "max_num_variables_to_send_coeffs": v.WHIR_MAX_NUM_VARIABLES_TO_SEND_COEFFS,
        "rs_domain_initial_reduction_factor": v.RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
        "rounds": [
            {
                "num_queries": r["num_queries"],
                "ood_samples": r.get("ood_samples", 0),
                "query_pow_bits": r["query_pow_bits"],
                "folding_pow_bits": r["folding_pow_bits"],
            }
            for r in c["rounds"]
        ],
    }
    for c in v.WHIR_CONFIGS.values()
]
pathlib.Path(sys.argv[1]).write_text(json.dumps(configs))
