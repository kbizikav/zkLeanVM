#!/usr/bin/env python3
"""Writes the numbers `Terminal/Check.lean` checks a terminal vector's parameter table against
(`RoundCert`, by configuration and round), as `ZkLeanVM/Chain/TableData.lean`, and prints the
bits `k` and the bound `L` of the first lists they are found for.

  python3 tools/params-cert.py TERMINAL_PROOF.json > ZkLeanVM/Chain/TableData.lean

The search is in floating point; what it finds is checked here in integers as `cfgOk` and
`termOk` check it, and again by Lean's kernel (`Chain/Table.lean`).
"""
import json
import math
import sys
from math import isqrt

P = 2130706433
Q = P**5
LQ = math.log2(Q)
N_TREES, BATCH_POW, T_NCONS, T_VALUES = 3, 4, 149, 898  # batchingPowBits, tNcons, tValues 2
V = 2**40


def factor(cfg, i):
    return cfg["first_folding_factor"] if i == 0 else cfg["subsequent_folding_factor"]


def nv(cfg, i):
    return max(cfg["num_variables"] - sum(factor(cfg, j) for j in range(i)), 0)


def lh(cfg, i):
    cut = 0 if i == 0 else cfg["rs_domain_initial_reduction_factor"] + (i - 1)
    return max(max(cfg["num_variables"] + cfg["log_inv_rate"] - cut, 0) - factor(cfg, i), 0)


def n_rounds(cfg):
    v = max(cfg["num_variables"] - cfg["first_folding_factor"] - cfg["max_num_variables_to_send_coeffs"], 0)
    return max(v + cfg["subsequent_folding_factor"] - 1, 0) // cfg["subsequent_folding_factor"]


def ceil_sqrt(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def cert(lh_, m, u, v=V):
    """The least numbers `RoundCert.ok lh m` accepts at the slack u / v, or None."""
    N, D = 2**lh_, 2**m - 1
    if lh_ > 24 or m < 1 or 2**m + 1 > N or u <= 0:
        return None
    a = -(-(u * N + ceil_sqrt(D * N * v * v)) // v)
    a = max(a, 2**m)
    if a > N or N * D >= a * a:
        return None
    M = max(3, ceil_sqrt(-(-(D * v * v) // (4 * u * u * N))))
    mu = max(ceil_sqrt(-(-((2 * M + 1) ** 2 * N) // (4 * D))) - 1, 0)
    while (2 * M + 1) ** 2 * N > 4 * (mu + 1) ** 2 * D:
        mu += 1
    h = max(-(-((2 * M + 1) ** 2 * N) // (12 * D)) - 1, 0)
    aD, ND = a - D, N - D
    num = 2 * (max(2 * mu - 1, 0) * h * aD + ND * (h + mu + 4 * D * mu * h) + (ND - 1) * mu * aD)
    c = dict(u=u, v=v, a=a, M=M, mu=mu, h=h, e=-(-num // aD))
    assert round_ok(lh_, m, c)
    return c


def round_ok(lh_, m, c):  # RoundCert.ok
    N, D = 2**lh_, 2**m - 1
    u, v, a, M, mu, h, e = (c[k] for k in "u v a M mu h e".split())
    return (
        lh_ <= 24 and 1 <= m and 2**m + 1 <= N and 0 < u and 0 < v and u * N <= a * v
        and D * N * v**2 <= (a * v - u * N) ** 2 and 2**m <= a and N * D < a * a and 3 <= M
        and D * v**2 <= 4 * u**2 * M**2 * N and (2 * M + 1) ** 2 * N <= 4 * (mu + 1) ** 2 * D
        and (2 * M + 1) ** 2 * N <= 12 * (h + 1) * D
        and 2 * (max(2 * mu - 1, 0) * h * (a - D) + (N - D) * (h + mu + 4 * D * mu * h)
                 + (N - D - 1) * mu * (a - D)) <= e * (a - D)
    )


def ell(cfg, cs, i):  # certL
    N, D, a = 2 ** lh(cfg, i), 2 ** nv(cfg, i + 1) - 1, cs[i]["a"]
    return N * (a - D) // (a * a - N * D)


def cfg_ok(cfg, cs, k, L, n=N_TREES, bpb=BATCH_POW):  # cfgOk
    R, rounds = n_rounds(cfg), cfg["rounds"]
    if len(rounds) != R + 1 or len(cs) != R + 1:
        return False
    for i in range(R + 1):
        r = rounds[i]
        if not (factor(cfg, i) <= nv(cfg, i) and round_ok(lh(cfg, i), nv(cfg, i + 1), cs[i])
                and 0 < r["num_queries"] and r["folding_pow_bits"] <= 32 and r["query_pow_bits"] <= 32
                and (ell(cfg, cs, i) * 2 + cs[i]["e"]) * 2**k <= Q * 2 ** r["folding_pow_bits"]):
            return False
    for i in range(R):
        r, l1 = rounds[i], ell(cfg, cs, i + 1)
        oo, nq = r["ood_samples"], r["num_queries"]
        if not (0 < oo
                and l1 * max(l1 - 1, 0) // 2 * (2 ** nv(cfg, i + 1) - 1) ** oo * 2**k <= Q**oo
                and (l1 * (oo + nq) * (2 ** lh(cfg, i)) ** nq + (cs[i]["a"] - 1) ** nq * Q) * 2**k
                <= Q * (2 ** lh(cfg, i)) ** nq * 2 ** r["query_pow_bits"]):
            return False
    r, l0 = rounds[R], ell(cfg, cs, 0)
    return (
        (cs[R]["a"] - 1) ** r["num_queries"] * 2**k
        <= (2 ** lh(cfg, R)) ** r["num_queries"] * 2 ** r["query_pow_bits"]
        and 2 * 2**k <= Q and 0 < n and bpb <= 32
        and (l0**n * (n - 1) + (n - 1) * cs[0]["e"]) * 2**k <= Q * 2**bpb
        and l0 * (cfg["commitment_ood_samples"] + n - 1) * 2**k <= Q and l0 <= L
    )


def term_ok(k, L):  # termOk
    return (
        5 * (L**2 * 2**30) * 2**k <= Q
        and (26 * (L**3 * T_NCONS) + L**3 * T_NCONS + L**3) * 2**k <= Q
        and L**3 * 11 * 2**k <= Q
        and (L**3 * (T_VALUES - 1) + (3 + 26) * L**3) * 2**k <= Q
    )


def bits(cfg, cs):
    """The bits of each condition a round's slack moves, by round."""
    R, rounds, out = n_rounds(cfg), cfg["rounds"], {}
    lg = lambda x: math.log2(x) if x > 0 else -math.inf
    for i in range(R + 1):
        if cs[i] is None:
            continue
        r, l = rounds[i], ell(cfg, cs, i)
        mine = [r["folding_pow_bits"] + LQ - lg(2 * l + cs[i]["e"])]
        if i == 0:
            mine += [
                BATCH_POW + LQ - lg(l**N_TREES * (N_TREES - 1) + (N_TREES - 1) * cs[0]["e"]),
                LQ - lg(l * (cfg["commitment_ood_samples"] + N_TREES - 1)),
                LQ - lg(5 * l**2 * 2**30), LQ - lg(27 * l**3 * T_NCONS + l**3), LQ - lg(11 * l**3),
                LQ - lg(l**3 * (T_VALUES - 1 + 29)),
            ]
        miss = lg(cs[i]["a"] - 1) - lh(cfg, i)
        if i == R:
            mine.append(r["query_pow_bits"] - r["num_queries"] * miss)
        for j in (i - 1, i):  # the queries of round j: this round's agreement, the next's list
            if 0 <= j < R and cs[j] is not None and cs[j + 1] is not None:
                rj, l1 = rounds[j], ell(cfg, cs, j + 1)
                mj = lg(cs[j]["a"] - 1) - lh(cfg, j)
                x = l1 * (rj["ood_samples"] + rj["num_queries"]) / 2**LQ + 2 ** (rj["num_queries"] * mj)
                mine.append(rj["query_pow_bits"] - lg(x))
                mine.append(rj["ood_samples"] * (LQ - lg(2 ** nv(cfg, j + 1) - 1)) - lg(l1 * (l1 - 1) // 2))
        out[i] = min(mine)
    return out


def best(cfg):
    R = n_rounds(cfg)
    if len(cfg["rounds"]) != R + 1:
        return None
    cs = [None] * (R + 1)
    for _ in range(2):  # a round's queries depend on the next round's list: twice over
        for i in range(R + 1):
            b1, c1 = -math.inf, None
            for j in range(16, 400):
                c = cert(lh(cfg, i), nv(cfg, i + 1), round(2 ** (-j / 16) * V))
                if c is None:
                    continue
                b = bits(cfg, cs[:i] + [c] + cs[i + 1:])[i]
                if b > b1:
                    b1, c1 = b, c
            if c1 is None:
                return None
            cs[i] = c1
    return cs


def lean_cfg(cfg):
    rounds = ", ".join(
        f"{{ numQueries := {r['num_queries']}, oodSamples := {r['ood_samples']}, "
        f"queryPowBits := {r['query_pow_bits']}, foldingPowBits := {r['folding_pow_bits']} }}"
        for r in cfg["rounds"])
    return (
        f"{{ logInvRate := {cfg['log_inv_rate']}, numVariables := {cfg['num_variables']},\n"
        f"      commitmentOodSamples := {cfg['commitment_ood_samples']}, "
        f"firstFoldingFactor := {cfg['first_folding_factor']},\n"
        f"      subsequentFoldingFactor := {cfg['subsequent_folding_factor']}, "
        f"maxNumVariablesToSendCoeffs := {cfg['max_num_variables_to_send_coeffs']},\n"
        f"      rsDomainInitialReductionFactor := {cfg['rs_domain_initial_reduction_factor']},\n"
        f"      rounds := [{rounds}] }}"
    ).replace("}, {", "},\n        {")


def lean_cert(c):
    f = lambda ks: ", ".join(f"{k} := {c[k]}" for k in ks.split())
    return "{ " + f("u v a") + ",\n       " + f("M mu h e") + " }"


if __name__ == "__main__":
    cfgs = json.load(open(sys.argv[1]))["whir_configs"]
    certs = [best(cfg) for cfg in cfgs]
    assert all(certs), "a shape the codes' lemmas do not cover, or no slack found"
    L = max(ell(cfg, cs, 0) for cfg, cs in zip(cfgs, certs))
    k = 0
    while term_ok(k + 1, L) and all(cfg_ok(cfg, cs, k + 1, L) for cfg, cs in zip(cfgs, certs)):
        k += 1
    print(f"k = {k}, L = {L}", file=sys.stderr)
    entries = ",\n".join(
        f"  ({lean_cfg(cfg)},\n    [" + ",\n     ".join(lean_cert(c) for c in cs) + "])"
        for cfg, cs in zip(cfgs, certs))
    print(f'''module

public import ZkLeanVM.Terminal.Check

@[expose] public section

/-!
# The node's parameter table, with the numbers it is checked against

Written by `tools/params-cert.py` from a terminal vector (`./check-all.sh vectors` writes it),
whose table `terminal-check` compares with this one. Checked in `Chain/Table.lean`.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- The bits the table is checked for: `ε = 1 / 2 ^ nodeBits`. -/
def nodeBits : ℕ := {k}

/-- A bound of the first lists. -/
def nodeList : ℕ := {L}

/-- **The node's parameter table**, each configuration with its rounds' numbers. -/
def nodeEntries : List (WhirConfig × List RoundCert) := [
{entries}]

end ZkLeanVM.Chain''')
