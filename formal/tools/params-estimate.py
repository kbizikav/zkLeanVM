#!/usr/bin/env python3
"""Estimates, in floating point, the bits at which a parameter table meets the conditions of
`Params` (Whir/Sound.lean) and `ZkParams` (Whir/ZkSound.lean), each code taken from
`roundCode_domPt` / `colCode_domPt` at a slack `eta` searched on a grid.

  python3 tools/params-estimate.py TABLE.json            # a list of configurations, not hidden
  python3 tools/params-estimate.py PROOF.json            # a profile vector: `whir_configs`, and
                                                         # `profile.zk` says which conditions
  python3 tools/params-estimate.py TERMINAL_PROOF.json   # a terminal vector (it has `fixed`): the
                                                         # conditions of `MParams` for three trees
                                                         # (Terminal/Opening.lean) and those on
                                                         # the first list in `terminal_sound`

An estimate, not a proof: nothing in the Lean depends on it. The tables are those
`./check-all.sh vectors` writes (zkvm_test_vectors/whir_configs.json, lean_profile_vectors/*).
"""
import json
import math
import sys

P = 2130706433
LQ = 5 * math.log2(P)  # log2 |EF|
ELL, MASK_RATE = 3, 6  # zkWhirEll, zkWhirMaskLogInvRate


def powfrac_bits(b):  # -log2 powFrac
    return -math.log2(math.ceil(P / 2**b) / P)


def idx_log(bits: int, A: int) -> float:
    """Only the low residues in the last block can have one extra representative."""
    blocks, last = divmod(P - 1, 2**bits)
    hits = A * blocks + min(A, last + 1)
    return math.log2(hits / P) if hits else -math.inf


def factor(cfg, i):
    return cfg["first_folding_factor"] if i == 0 else cfg["subsequent_folding_factor"]


def nv(cfg, i):
    return cfg["num_variables"] - sum(factor(cfg, j) for j in range(i))


def lh(cfg, i):
    cut = 0 if i == 0 else cfg["rs_domain_initial_reduction_factor"] + (i - 1)
    return cfg["num_variables"] + cfg["log_inv_rate"] - cut - factor(cfg, i)


def n_rounds(cfg):
    v = max(cfg["num_variables"] - cfg["first_folding_factor"] - cfg["max_num_variables_to_send_coeffs"], 0)
    return max(v + cfg["subsequent_folding_factor"] - 1, 0) // cfg["subsequent_folding_factor"]


def code(N, D, eta):
    """Agreement, list size and exceptions of the code of degree at most D on N points."""
    rho = D / N
    a = math.ceil((math.sqrt(rho) + eta) * N)
    if a > N or a * a <= N * D or a <= D:
        return None
    ell = max(N * (a - D) // (a * a - N * D), 1)
    t = max(math.ceil(math.sqrt(rho) / (2 * eta)), 3) + 0.5
    mu = math.ceil(t / math.sqrt(rho)) - 1
    h = math.ceil(t * t / (3 * rho)) - 1
    theta = (N - D) / (a - D)
    e = 2 * ((2 * mu - 1) * h + theta * (h + mu + 4 * D * mu * h) + (N - D - 1) * mu)
    return a, ell, e


def plain_bits(cfg, etas, _=None):
    R, rounds = n_rounds(cfg), cfg["rounds"]
    if len(rounds) != R + 1:
        return None
    cs = []
    for i in range(R + 1):
        m = nv(cfg, i + 1)
        if m < 1 or lh(cfg, i) > 24 or 2**m + 1 > 2 ** lh(cfg, i):
            return None
        cs.append(code(2 ** lh(cfg, i), 2**m - 1, etas[i]))
        if cs[-1] is None:
            return None
    out = {}
    for i in range(R + 1):
        a, ell, e = cs[i]
        r = rounds[i]
        out[f"fold{i}"] = powfrac_bits(r["folding_pow_bits"]) + LQ - math.log2(2 * ell + e)
        if i < R:
            if r["ood_samples"] == 0:
                return None
            l1 = cs[i + 1][1]
            pairs = l1 * (l1 - 1) / 2
            out[f"ood{i}"] = (-math.log2(pairs) if pairs else 999) + r["ood_samples"] * (
                LQ - math.log2(max(2 ** nv(cfg, i + 1) - 1, 1))
            )
            x = l1 * (r["ood_samples"] + r["num_queries"]) / 2**LQ + 2 ** (
                r["num_queries"] * idx_log(lh(cfg, i), a - 1)
            )
            out[f"query{i}"] = powfrac_bits(r["query_pow_bits"]) - math.log2(x)
        else:
            out["last"] = powfrac_bits(r["query_pow_bits"]) - r["num_queries"] * idx_log(lh(cfg, i), a - 1)
    return out


N_TREES, BATCH_POW, T_NCONS, T_VALUES = 3, 4, 149, 898  # batchingPowBits, tNcons, tValues 2


def terminal_bits(cfg, etas, _=None):
    """`MParams cfg eps 3 batchingPowBits`, the proof of work a plain `2^-bits` and an index's
    chance `(a - 1) / 2^lh`; then `terminal_sound`'s four conditions with `L` the first list."""
    R, rounds = n_rounds(cfg), cfg["rounds"]
    if len(rounds) != R + 1:
        return None
    cs = []
    for i in range(R + 1):
        m = nv(cfg, i + 1)
        if m < 1 or lh(cfg, i) > 24 or 2**m + 1 > 2 ** lh(cfg, i):
            return None
        cs.append(code(2 ** lh(cfg, i), 2**m - 1, etas[i]))
        if cs[-1] is None:
            return None
    L, e0 = cs[0][1], cs[0][2]
    out = {
        "t0_lambda": BATCH_POW + LQ - math.log2(L**N_TREES * (N_TREES - 1) + (N_TREES - 1) * e0),
        "t0_theta": LQ - math.log2(L * (cfg["commitment_ood_samples"] + N_TREES - 1)),
        "t0_e1": LQ - math.log2(5 * L**2 * 2**30),
        "t0_e2": LQ - math.log2(27 * L**3 * T_NCONS + L**3),
        "t0_e3": LQ - math.log2(11 * L**3),
        "t0_e4": LQ - math.log2(L**3 * (T_VALUES - 1 + 29)),
    }
    for i in range(R + 1):
        a, ell, e = cs[i]
        r = rounds[i]
        miss = math.log2(a - 1) - lh(cfg, i)
        out[f"fold{i}"] = r["folding_pow_bits"] + LQ - math.log2(2 * ell + e)
        if i < R:
            if r["ood_samples"] == 0:
                return None
            l1 = cs[i + 1][1]
            pairs = l1 * (l1 - 1) / 2
            out[f"ood{i}"] = (-math.log2(pairs) if pairs else 999) + r["ood_samples"] * (
                LQ - math.log2(max(2 ** nv(cfg, i + 1) - 1, 1))
            )
            x = l1 * (r["ood_samples"] + r["num_queries"]) / 2**LQ + 2 ** (r["num_queries"] * miss)
            out[f"query{i}"] = r["query_pow_bits"] - math.log2(x)
        else:
            out["last"] = r["query_pow_bits"] - r["num_queries"] * miss
    return out


def oracle(cfg, i):
    rate = cfg["log_inv_rate"] + sum(
        factor(cfg, r) - (cfg["rs_domain_initial_reduction_factor"] if r == 0 else 1) for r in range(i)
    )
    rand = cfg["rounds"][i]["num_queries"] if i < len(cfg["rounds"]) else 0
    return dict(vars=nv(cfg, i), fold=factor(cfg, i), rand=rand, lh=nv(cfg, i) - factor(cfg, i) + rate)


def zk_bits(cfg, etas, eta_m):
    R, rounds, mq = n_rounds(cfg), cfg["rounds"], cfg["mask_queries"]
    if len(rounds) != R + 1:
        return None
    mask_len = max([ELL] + [r["num_queries"] + r["ood_samples"] for r in rounds[:R]])
    mld = (mask_len + mq - 1).bit_length() + MASK_RATE
    cm = code(2**mld, mask_len + mq - 1, eta_m)
    if cm is None:
        return None
    am, lm, em = cm
    cs, os_ = [], []
    for i in range(R + 1):
        o, o1 = oracle(cfg, i), oracle(cfg, i + 1)
        D = 2 ** o1["vars"] + o["rand"]
        if o["lh"] > 24 or D + 1 > 2 ** o["lh"]:
            return None
        cs.append(code(2 ** o["lh"], D - 1, etas[i]))
        if cs[-1] is None:
            return None
        os_.append((o, o1))
    out, count = {}, 0
    for i in range(R + 1):
        a, ell, e = cs[i]
        o, o1 = os_[i]
        r = rounds[i]
        count += o["fold"] if i == 0 else 1 + o["fold"]
        joint = math.log2(ell) + (i + 1) * math.log2(lm)  # the list times the mask trees' lists
        out[f"eps{i}"] = LQ - joint
        out[f"fold{i}"] = powfrac_bits(r["folding_pow_bits"]) + LQ - math.log2(2 * 2**joint + e)
        if i < R:
            if r["ood_samples"] == 0:
                return None
            l1 = cs[i + 1][1]
            pairs = max(l1 * lm * (l1 * lm - 1) / 2, 1e-300)
            out[f"ood{i}"] = -math.log2(pairs) + r["ood_samples"] * (
                LQ - math.log2(2 ** o1["vars"] + o["rand"] + r["ood_samples"] - 1)
            )
            x = 2 ** (
                math.log2(l1) + (i + 2) * math.log2(lm) + math.log2(r["ood_samples"] + o["rand"]) - LQ
            ) + 2 ** (o["rand"] * idx_log(o["lh"], a - 1))
            out[f"query{i}"] = powfrac_bits(r["query_pow_bits"]) - math.log2(x)
        else:
            out["gamma"] = LQ - math.log2(e + em + ell * lm)
            x = (
                2 ** (mld + math.log2(max(count - 1, 1)) - LQ)
                + 2 ** (mq * idx_log(mld, am - 1))
                + 2 ** (o["rand"] * idx_log(o["lh"], a - 1))
            )
            out["base"] = powfrac_bits(r["query_pow_bits"]) - math.log2(x)
    return out


def best(cfg, bits, eta_m=None):
    """Each round's slack in turn: the queries want it small, the list and the exceptions large."""
    R, etas = n_rounds(cfg), []
    for i in range(R + 1):
        b1, e1 = -1, None
        for eta in (2 ** (-k / 4) for k in range(4, 160)):
            o = bits(cfg, etas + [eta] + [1e-2] * (R - i), eta_m)
            if o is None:
                continue
            mine = [f"fold{i}", f"eps{i}", f"ood{i}", f"query{i}", f"ood{i - 1}", f"query{i - 1}"]
            mine += ["last", "gamma", "base"] if i == R else []
            mine += [k for k in o if k.startswith("t0_")] if i == 0 else []
            b = min(o[k] for k in mine if k in o)
            if b > b1:
                b1, e1 = b, eta
        if e1 is None:
            return None
        etas.append(e1)
    return bits(cfg, etas, eta_m)


def best_zk(cfg):
    outs = (best(cfg, zk_bits, 2 ** (-k / 2)) for k in range(2, 24))
    return max((o for o in outs if o), key=lambda o: min(o.values()), default=None)


if __name__ == "__main__":
    d = json.load(open(sys.argv[1]))
    terminal = isinstance(d, dict) and "fixed" in d
    zk = isinstance(d, dict) and not terminal and d["profile"]["zk"]
    for cfg in d["whir_configs"] if isinstance(d, dict) else d:
        o = best(cfg, terminal_bits) if terminal else best_zk(cfg) if zk else best(cfg, plain_bits)
        tag = f"rate {cfg['log_inv_rate']} vars {cfg['num_variables']:2d}"
        if o is None:
            print(tag, "n/a")  # a shape the codes' lemmas do not cover, or no slack found
        else:
            k = min(o, key=o.get)
            print(tag, f"min {o[k]:.1f} at {k}:", " ".join(f"{a}={b:.0f}" for a, b in o.items()))
