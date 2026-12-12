"""Standalone pure-stdlib exact verification engine for AuditedMultitask (AMC-VB).

Uses 100% Python 3.10+ standard library only (zero third-party runtime dependencies).
All numerical, polynomial, combinatorial, and contract-theory checks use exact
`fractions.Fraction` and arbitrary-precision integer arithmetic (`max_abs_error == "0"`).

Exploratory-solver disclosure: during preliminary hypothesis exploration (not shipped as
proof evidence), numerical linear programming (SciPy/NumPy) and symbolic algebra (SymPy)
were used solely as heuristic candidate search to discover Farkas duals and polynomial
decompositions prior to exact rational verification. Every theorem in the paper is proved
in the Lean 4.36.0 kernel, and every check in this script is exact integer/rational arithmetic.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import time
from typing import Any

VERIFY_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = VERIFY_DIR.parent

EXPECTED_MATHLIB_REV: str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_TOOLCHAIN: str = "leanprover/lean4:v4.36.0"
EXPECTED_PACKAGE_NAME: str = "audited_multitask_contracts"
EXPECTED_BARREL_REL: str = "AuditedMultitask.lean"
EXPECTED_BARREL_LINES: int = 24
EXPECTED_BARREL_BYTES: int = 878
EXPECTED_BARREL_SHA256: str = (
    "b1ac5d8548923ad217ac634fd2086d7108788b59568b2f6de6e803e9f576781b"
)
EXPECTED_STATEMENT_SHA256: str = (
    "4aa013c7a479852713bb4b2d032a3fe495aa0e0367b4c19448ac0aa0247bc7de"
)
EXPECTED_MASTER_SHA256: str = (
    "46fde7883a9c7e1a8bdeb192a3a2be3e37d5f34631301eac189d9b1a3898a5b1"
)

MASTER_THEOREMS: tuple[str, ...] = (
    "AuditedMultitask.foundationSpec",
    "AuditedMultitask.mainTheorem1Spec",
    "AuditedMultitask.mainTheorem2Spec",
    "AuditedMultitask.mainTheorem3Spec",
    "AuditedMultitask.mainTheorem4Spec",
    "AuditedMultitask.nonVacuitySpec",
    "AuditedMultitask.auditedMultitaskMasterSpec",
)

FORBIDDEN_LEAN_KEYWORDS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "csimp",
    "partial",
    "maxHeartbeats",
)

STATEMENT_FORBIDDEN_TOKENS: tuple[str, ...] = (
    "theorem",
    "lemma",
    "example",
    "by",
    *FORBIDDEN_LEAN_KEYWORDS,
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
)


@dataclass(frozen=True)
class ModuleSpec:
    filename: str
    lines: int
    bytes_len: int
    src_thms: int
    kernel_thms: int
    non_internal_decls: int
    internal_thms: int
    total_decls: int
    sha256: str
    mathlib_imps: int
    local_imps: tuple[str, ...]
    key_symbols: tuple[str, ...]

    @property
    def module(self) -> str:
        return f"AuditedMultitask.{self.filename.removesuffix('.lean')}"

    @property
    def rel_path(self) -> str:
        return f"AuditedMultitask/{self.filename}"


MODULE_MANIFEST: tuple[ModuleSpec, ...] = (
    ModuleSpec(
        "Statement.lean", 795, 45_679, 0, 0, 131, 27, 203,
        EXPECTED_STATEMENT_SHA256, 9, (),
        ("MultitaskInstance", "AuditTree", "NonAdaptiveContract", "SeparableAuditContract",
         "FoundationSpec", "MainTheorem1Spec", "MainTheorem2Spec", "MainTheorem3Spec",
         "MainTheorem4Spec", "NonVacuitySpec", "AuditedMultitaskMasterSpec"),
    ),
    ModuleSpec(
        "Core.lean", 1_594, 80_421, 43, 53, 80, 106, 256,
        "0cfce690f591cdc1411b88592af3791114c55c0fbafa510496af0baeeb16a142", 7,
        ("AuditedMultitask.Statement",),
        ("mainTheorem1a", "single_shirk_telescope", "uncertainty_principle",
         "spotAudit_tightness", "finite_budget_equilibrium_attainment"),
    ),
    ModuleSpec(
        "PoSep.lean", 1_357, 69_472, 34, 34, 35, 119, 174,
        "b98338d140493e82ecf877f9c5a7f2a23b61786e28a2cfed6fc58a8f4cb0d5b6", 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core"),
        ("foundation_F3_recovery", "posep_minPay_upper", "posep_minBudget_upper",
         "posep_minPay_tight", "posep_minBudget_tight", "failFast_aon_savings",
         "mitten_adjacent_swap"),
    ),
    ModuleSpec(
        "AdaptGap.lean", 451, 23_022, 12, 12, 14, 31, 47,
        "a2b160aad29f011ddd6a6de0e7a92306a863b8aa3414fa44bf6c87e0213d7088", 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core"),
        ("adaptGap_tree_upper", "adaptGap_nonAdapt_lower",
         "mainTheorem1c_adaptivity_gap", "nonVacuity_NV1"),
    ),
    ModuleSpec(
        "Russo.lean", 1_322, 72_057, 33, 33, 34, 63, 107,
        "1263c11e939f6cf95cb6f8b1b951d54cf50c837db08aa6c68f765094baf92b0d", 3,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core"),
        ("binomPeak_le_two_div_sqrt", "binomPMF_unimodal",
         "russo_abel_minBudget_barrier", "exactK_aon_minBudget_barrier"),
    ),
    ModuleSpec(
        "PhaseBase.lean", 841, 44_711, 21, 21, 23, 106, 132,
        "c50bdc3e2e1b882adb55a4fe051f02d37ffe3124fa7e8fcda29b23b156bbd8ba", 5,
        ("AuditedMultitask.Statement",),
        ("phasePotential", "one_add_p_mul_binomPMF_le", "phasePotential_mono_highRel"),
    ),
    ModuleSpec(
        "PhaseMain.lean", 1_527, 82_374, 23, 23, 28, 117, 159,
        "1022afb62cd8a07d02ec3cef779114d85762010f5af04d47420b16885fcadd60", 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core",
         "AuditedMultitask.PoSep", "AuditedMultitask.PhaseBase"),
        ("adaptive_k1_optimal_of_bellman", "regime2_nonAdapt_lower",
         "regime2_adaptive_strict_witness", "regime3_nonAdapt_strict_witness",
         "aon_bounded_batch_size", "mainTheorem2c", "nonVacuity_NV2"),
    ),
    ModuleSpec(
        "TP2.lean", 1_892, 98_123, 37, 37, 41, 150, 195,
        "71277f1730467e25dd9ccdac2a258077ea78df13df922ed97c8b91a36cba3065", 2,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core"),
        ("cauchy_binet_tp2", "isPF2_binomPMF", "hyperBinomPMF_tp2",
         "threshold_optimality_3a"),
    ),
    ModuleSpec(
        "TwoConstraint.lean", 706, 35_503, 12, 12, 13, 107, 120,
        "7dca5fbc31a567693980f5147d998e5b721420bed4b716d5cc6d07bfa3311b47", 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core", "AuditedMultitask.TP2"),
        ("hyperBinomTail_second_diff_k1", "hyperBinomTail_second_diff",
         "threshold_convex_then_concave", "two_constraint_reduction_3b"),
    ),
    ModuleSpec(
        "Complexity.lean", 1_176, 62_763, 17, 17, 19, 106, 127,
        "eb7a7b6d66fe2f516a48d3173ede5c13d275b993c504539cf550dcd6a6847a51", 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core"),
        ("icSlack_submodular", "stCutCap_eq_icSlack", "minPayLP_k1_closed_form",
         "nonPrefix_witness_4a", "partition_iff_minPay_4b"),
    ),
    ModuleSpec(
        "NonVacuity.lean", 287, 14_205, 18, 18, 22, 17, 43,
        "0c6829eb23fa5f00b57a0c6edfc0b172820bdcb382dd4a38e3ef40497e809e22", 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core", "AuditedMultitask.PoSep",
         "AuditedMultitask.AdaptGap", "AuditedMultitask.Russo", "AuditedMultitask.PhaseMain",
         "AuditedMultitask.TP2", "AuditedMultitask.TwoConstraint", "AuditedMultitask.Complexity"),
        ("nv1_witness", "nv2_witness", "nv3_witness", "nv4_witness",
         "nv5_witness", "nonVacuitySpec_proved"),
    ),
    ModuleSpec(
        "Master.lean", 141, 7_900, 7, 7, 7, 0, 7,
        EXPECTED_MASTER_SHA256, 0,
        ("AuditedMultitask.Statement", "AuditedMultitask.Core", "AuditedMultitask.PoSep",
         "AuditedMultitask.AdaptGap", "AuditedMultitask.Russo", "AuditedMultitask.PhaseBase",
         "AuditedMultitask.PhaseMain", "AuditedMultitask.TP2", "AuditedMultitask.TwoConstraint",
         "AuditedMultitask.Complexity", "AuditedMultitask.NonVacuity"),
        ("foundationSpec", "mainTheorem1Spec", "mainTheorem2Spec",
         "mainTheorem3Spec", "mainTheorem4Spec", "nonVacuitySpec",
         "auditedMultitaskMasterSpec"),
    ),
)

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "title": "Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions, Adaptivity Separations, and Complexity Dichotomies",
    "canonical_anchors": (
        "arXiv:2109.14260v2",
        "arXiv:2603.17212v2",
        "arXiv:2612.06008v1",
    ),
    "exploratory_solver_disclosure": (
        "During preliminary hypothesis exploration (not shipped as proof evidence), numerical linear "
        "programming (SciPy/NumPy) and symbolic algebra (SymPy) were used solely as heuristic candidate "
        "search for Farkas duals and polynomial decompositions prior to exact rational verification. "
        "All shipped Python checks use 100% standard-library exact Fraction/int arithmetic "
        "(max_abs_error == 0), and all mathematical theorems are proved in the Lean 4.36.0 kernel."
    ),
    "open_boundaries": (
        "Complexity of uniform-capacity |A| <= k heterogeneous Min-Pay when k = Theta(m) is part of the input.",
        "Exact worst-case Min-Budget adaptivity gap sup B_na / B_ad for k >= 3 (proved in [3/2, 2] at k = 2 and <= k generally).",
        "Closed-form formula for the low-reliability (p + q < 1) adaptive anti-bundling threshold lambda*_adapt(p, q).",
        "Correlated / MMLRP task outcomes beyond independence under verification bottlenecks k < m.",
    ),
}

_Z = Fraction(0)
_ONE = Fraction(1)
Poly3 = dict[tuple[int, int, int], int]


def _p_add(a: Poly3, b: Poly3, sign: int = 1) -> Poly3:
    out = dict(a)
    for mon, coeff in b.items():
        val = out.get(mon, 0) + sign * coeff
        if val:
            out[mon] = val
        else:
            out.pop(mon, None)
    return out


def _p_mul(a: Poly3, b: Poly3) -> Poly3:
    out: Poly3 = {}
    for (a0, a1, a2), ca in a.items():
        for (b0, b1, b2), cb in b.items():
            key = (a0 + b0, a1 + b1, a2 + b2)
            out[key] = out.get(key, 0) + ca * cb
    return {k: v for k, v in out.items() if v}


def _p_pow(base: Poly3, exp: int) -> Poly3:
    res, cur, e = {(0, 0, 0): 1}, dict(base), exp
    while e > 0:
        if e & 1:
            res = _p_mul(res, cur)
        e >>= 1
        if e:
            cur = _p_mul(cur, cur)
    return res


def _p_scale(a: Poly3, factor: int) -> Poly3:
    return {} if factor == 0 else {k: v * factor for k, v in a.items()}


def _dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), _Z)


def binom_pmf(n: int, p: Fraction) -> list[Fraction]:
    return [Fraction(math.comb(n, j)) * (p**j) * ((1 - p) ** (n - j)) for j in range(n + 1)]


def binom_tail(k: int, s: int, x: Fraction) -> Fraction:
    return sum(binom_pmf(k, x)[max(0, s) :], _Z)


def binom_mode_peak(n: int, p: Fraction) -> Fraction:
    return max(binom_pmf(n, p))


def hyper_binom_pmf(m: int, k: int, ell: int, p: Fraction, q: Fraction) -> list[Fraction]:
    den, pmf = math.comb(m, k), [_Z] * (k + 1)
    for j in range(max(0, k - (m - ell)), min(k, ell) + 1):
        w_h = Fraction(math.comb(ell, j) * math.comb(m - ell, k - j), den)
        bp, bq = binom_pmf(j, p), binom_pmf(k - j, q)
        for x, px in enumerate(bp):
            for y, qy in enumerate(bq):
                pmf[x + y] += w_h * px * qy
    return pmf


def eval_minpay_ic_slack(
    c: list[Fraction], rho: list[Fraction], w: dict[tuple[int, ...], Fraction], shirk_mask: int
) -> Fraction:
    lhs = sum(
        (wt * (1 - math.prod((rho[i] for i in aset if (shirk_mask >> i) & 1), start=_ONE)) for aset, wt in w.items()),
        _Z,
    )
    return lhs - sum((c[i] for i in range(len(c)) if (shirk_mask >> i) & 1), _Z)


def verify_main_thm1() -> dict[str, Any]:
    """Verify PoSep(m, k) = k, I(delta) adaptivity separation, fail-fast savings, and Mitten swap."""
    posep_rows: list[dict[str, Any]] = []
    for m, k, rho in ((4, 2, Fraction(1, 2)), (4, 3, Fraction(3, 4)), (5, 2, Fraction(2, 3)), (6, 3, Fraction(4, 5))):
        opt_b, opt_s = Fraction(m) / (1 - rho**k), Fraction(m) / (1 - rho)
        ratio = opt_s / opt_b
        assert ratio == sum((rho**r for r in range(k)), _Z) <= k
        subs = list(itertools.combinations(range(m), k))
        w_unif = {a: opt_b / len(subs) for a in subs}
        slacks = [eval_minpay_ic_slack([_ONE] * m, [rho] * m, w_unif, sh) for sh in range(1, 1 << m)]
        assert min(slacks) == 0 and slacks[-1] == 0
        posep_rows.append({"m": m, "k": k, "rho": str(rho), "opt_bundled": str(opt_b), "ratio": str(ratio)})

    rho_hi = Fraction(999, 1000)
    ratio_mp_hi = (1 - rho_hi**3) / (1 - rho_hi)
    assert Fraction(299, 100) < ratio_mp_hi < 3

    m_mb, k_mb, p_lo = 4, 3, Fraction(1, 1000)
    b_or = Fraction(m_mb) / (k_mb * p_lo * ((1 - p_lo) ** (k_mb - 1)))
    f_or = [1 - hyper_binom_pmf(m_mb, k_mb, ell, p_lo, _Z)[0] for ell in range(m_mb + 1)]
    or_slacks = [b_or * (f_or[m_mb] - f_or[ell]) - (m_mb - ell) for ell in range(m_mb)]
    assert min(or_slacks) == 0 and or_slacks[m_mb - 1] == 0
    ratio_mb_hi = (Fraction(m_mb) / p_lo) / b_or
    assert ratio_mb_hi == k_mb * ((1 - p_lo) ** (k_mb - 1)) > Fraction(k_mb) - Fraction(1, 100)

    adapt_rows: list[dict[str, str]] = []
    for d in (Fraction(1, 10), Fraction(1, 20), Fraction(1, 100)):
        tasks = ((d, Fraction(1, 2), Fraction(1, 2) - d), (d / 2, _ONE, 1 - d), (d / 2, d, _Z))
        b_ad = Fraction(3) / (3 - 4 * d)
        p_full = tasks[0][1] * tasks[1][1] + (1 - tasks[0][1]) * tasks[2][1]
        slacks_7 = []
        for eff in range(7):
            x = [tasks[i][1] if (eff >> i) & 1 else tasks[i][2] for i in range(3)]
            saved = sum((tasks[i][0] for i in range(3) if not ((eff >> i) & 1)), _Z)
            slacks_7.append(b_ad * (p_full - (x[0] * x[1] + (1 - x[0]) * x[2])) - saved)
        assert len(slacks_7) == 7 and min(slacks_7) == 0

        y, cap = (Fraction(1, 2), _ONE, _ONE), d * (1 + d)
        rhs, max_det = sum((y[i] * tasks[i][0] for i in range(3)), _Z), _Z
        for i in range(3):
            c1 = [y[i] * ((tasks[i][1] if yi else 1 - tasks[i][1]) - (tasks[i][2] if yi else 1 - tasks[i][2])) for yi in (0, 1)]
            b1 = max(sum((c1[b] for b in range(2) if (v >> b) & 1), _Z) for v in range(4))
            assert b1 == y[i] * (tasks[i][1] - tasks[i][2]) <= cap
            max_det = max(max_det, b1)
        for i, j in ((0, 1), (0, 2), (1, 2)):
            c2 = [
                y[i] * ((tasks[i][1] if yi else 1 - tasks[i][1]) - (tasks[i][2] if yi else 1 - tasks[i][2]))
                * (tasks[j][1] if yj else 1 - tasks[j][1])
                + y[j] * (tasks[i][1] if yi else 1 - tasks[i][1])
                * ((tasks[j][1] if yj else 1 - tasks[j][1]) - (tasks[j][2] if yj else 1 - tasks[j][2]))
                for yi in (0, 1) for yj in (0, 1)
            ]
            b2 = max(sum((c2[b] for b in range(4) if (v >> b) & 1), _Z) for v in range(16))
            assert b2 <= cap
            max_det = max(max_det, b2)
        assert max_det == cap
        b_na_lb = rhs / max_det
        gap = b_na_lb / b_ad
        assert b_na_lb == Fraction(3) / (2 * (1 + d)) and gap == (3 - 4 * d) / (2 * (1 + d)) < 2
        adapt_rows.append({"delta": str(d), "B_ad": str(b_ad), "B_na_lb": str(b_na_lb), "ratio_lb": str(gap)})

    for k in (2, 3, 4):
        for p in (_Z, Fraction(1, 2), Fraction(3, 4), _ONE):
            ff = Fraction(3) * sum((p**r for r in range(k)), _Z)
            assert (ff == Fraction(3) * (1 - p**k) / (1 - p) < 3 * k) if p < 1 else (ff == 3 * k)

    het = [(Fraction(2), Fraction(1, 2)), (Fraction(3), _ONE), (_ONE, Fraction(1, 3)), (Fraction(5), Fraction(3, 4))]

    def seq_cost(order: tuple[int, ...]) -> Fraction:
        tot, pref = _Z, _ONE
        for idx in order:
            tot, pref = tot + pref * het[idx][0], pref * het[idx][1]
        return tot

    all_orders = list(itertools.permutations(range(4)))
    best_cost = min(seq_cost(o) for o in all_orders)
    opt_order = min(o for o in all_orders if seq_cost(o) == best_cost)
    for r in range(3):
        vi, pi = het[opt_order[r]]
        vj, pj = het[opt_order[r + 1]]
        assert vi * (1 - pj) <= vj * (1 - pi)
        sw = list(opt_order)
        sw[r], sw[r + 1] = sw[r + 1], sw[r]
        pref_r = math.prod((het[opt_order[t]][1] for t in range(r)), start=_ONE)
        assert seq_cost(tuple(sw)) - best_cost == pref_r * (vj * (1 - pi) - vi * (1 - pj)) >= 0

    return {
        "passed": True,
        "posep_rows": posep_rows,
        "posep_minpay_asymp_ratio": str(ratio_mp_hi),
        "posep_minbudget_asymp_ratio": str(ratio_mb_hi),
        "adaptivity_gap_rows": adapt_rows,
        "failfast_opt_order": list(opt_order),
        "failfast_opt_cost": str(best_cost),
    }


def _verify_barycentric_psi_polynomials() -> dict[str, int]:
    t_p, d_p, w_p = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}
    s_tot = _p_add(_p_add(t_p, d_p), _p_scale(w_p, 2))
    p_num, q_num, one_m_q = _p_add(_p_add(t_p, d_p), w_p), _p_add(t_p, w_p), _p_add(d_p, w_p)
    den_p = _p_mul(p_num, _p_add(_p_add(t_p, d_p), _p_scale(w_p, 3)))
    den_q = _p_mul(q_num, _p_add(_p_add(t_p, _p_scale(d_p, 2)), _p_scale(w_p, 3)))
    interior = total = 0
    for k in (2, 3, 4, 5):
        sk_m1 = _p_pow(s_tot, k - 1)
        kp_s, kq_s = _p_scale(_p_mul(p_num, sk_m1), k), _p_scale(_p_mul(q_num, sk_m1), k)
        for s in range(0, k + 1):
            tp: Poly3 = {}
            tq: Poly3 = {}
            for j in range(s, k + 1):
                c_kj = math.comb(k, j)
                tp = _p_add(tp, _p_scale(_p_mul(_p_pow(p_num, j), _p_pow(w_p, k - j)), c_kj))
                tq = _p_add(tq, _p_scale(_p_mul(_p_pow(q_num, j), _p_pow(one_m_q, k - j)), c_kj))
            diff = _p_add(_p_mul(_p_add(kp_s, tp, -1), den_q), _p_mul(_p_add(kq_s, tq, -1), den_p), -1)
            assert all(coeff >= 0 for coeff in diff.values())
            total += 1
            interior += int(1 <= s <= k - 1)
    assert interior == 10 and total == 18
    return {"interior_barycentric_checked": interior, "total_barycentric_checked": total}


def verify_main_thm2() -> dict[str, Any]:
    """Verify Uncertainty Principle, Russo-Abel barrier, 3-regime phase diagram, and reversals."""
    het = (
        (_ONE, Fraction(4, 5), Fraction(2, 5), Fraction(2)),
        (Fraction(2), Fraction(3, 4), Fraction(1, 4), Fraction(3)),
        (Fraction(3), _ONE, Fraction(1, 2), Fraction(5)),
    )
    b_min = sum((ci / (pi - qi) for ci, pi, qi, _ in het), _Z)
    rhs_unc = sum((vi * ci / (pi - qi) for ci, pi, qi, vi in het), _Z)
    assert b_min == Fraction(25, 2) and rhs_unc == Fraction(47)
    for cap_b in (b_min, Fraction(20)):
        alphas = [ci / (cap_b * (pi - qi)) for ci, pi, qi, _ in het]
        assert sum(alphas, _Z) <= 1 and cap_b * sum((het[i][3] * alphas[i] for i in range(3)), _Z) == rhs_unc
        for eff in range(7):
            lhs_e = sum((alphas[i] * cap_b * (het[i][1] - het[i][2]) for i in range(3) if not ((eff >> i) & 1)), _Z)
            rhs_e = sum((het[i][0] for i in range(3) if not ((eff >> i) & 1)), _Z)
            assert lhs_e == rhs_e

    p_grid = sorted({Fraction(a, d) for d in (2, 3, 4, 5, 6, 8) for a in range(d + 1)})
    peak_checks = 0
    for n in range(1, 21):
        for p in p_grid:
            bs = binom_mode_peak(n, p)
            assert (bs**2) * (n * p * (1 - p) + 1) <= 4 and (bs**2) * (2 * n * p * (1 - p) + 1) <= 1
            peak_checks += 1
    for r in range(1, 16):
        for p in p_grid:
            assert (r + 1) * binom_mode_peak(r, p) >= r * binom_mode_peak(r - 1, p)

    russo_checks = 0
    for m, k, p, q in ((4, 3, Fraction(3, 4), Fraction(1, 4)), (5, 4, Fraction(4, 5), Fraction(2, 5))):
        bp_k, bq_k, bp_km1 = binom_pmf(k, p), binom_pmf(k, q), binom_pmf(k - 1, p)
        b_star, tv_k = max(bp_km1), sum((abs(a - b) for a, b in zip(bp_k, bq_k)), _Z) / 2
        mode_idx, cap_b, pmf_m1 = max(range(k), key=lambda j: bp_km1[j]), Fraction(10), hyper_binom_pmf(m, k, m - 1, p, q)
        contracts = (
            [cap_b if j > mode_idx else _Z for j in range(k + 1)],
            [cap_b if j % 2 == 1 else _Z for j in range(k + 1)],
            [cap_b if j == k else _Z for j in range(k + 1)],
        )
        for idx, t_vec in enumerate(contracts):
            e_full, e_zero, e_m1 = _dot(t_vec, bp_k), _dot(t_vec, bq_k), _dot(t_vec, pmf_m1)
            diffs = [t_vec[j + 1] - t_vec[j] for j in range(k)]
            abel = sum((diffs[j] * (binom_tail(k, j + 1, p) - binom_tail(k, j + 1, q)) for j in range(k)), _Z)
            russo_m1 = Fraction(k, m) * (p - q) * _dot(diffs, bp_km1)
            bound_m1 = Fraction(k, m) * (p - q) * cap_b * b_star
            assert e_full - e_zero == abel and abs(e_full - e_zero) <= cap_b * tv_k
            assert e_full - e_m1 == russo_m1 and (russo_m1 == bound_m1 if idx == 0 else russo_m1 <= bound_m1)
            if e_full > e_zero and russo_m1 > 0:
                b_need = max(Fraction(m) / ((e_full - e_zero) / cap_b), _ONE / (russo_m1 / cap_b))
                assert b_need >= max(Fraction(m) / (k * (p - q) * b_star), Fraction(m) / tv_k)
            russo_checks += 1

    psi_stats = _verify_barycentric_psi_polynomials()
    p_hi, q_hi, m_hi = Fraction(3, 4), Fraction(1, 2), 2
    assert (p_hi * q_hi) / (2 - p_hi - q_hi) == Fraction(1, 2) and (p_hi * q_hi) / (1 - q_hi) == Fraction(3, 4)
    w2 = Fraction(m_hi) / (p_hi**2 - q_hi**2)
    assert w2 == Fraction(32, 5) <= Fraction(m_hi) / (p_hi - q_hi) == Fraction(8)
    assert w2 * (p_hi**2 - p_hi * q_hi) >= 1 and w2 * (p_hi**2 - q_hi**2) == m_hi

    def hi_costs(lam: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        return Fraction(m_hi) * (p_hi + lam) / (p_hi - q_hi), w2 * (p_hi**2 + lam * (1 + p_hi)), w2 * (p_hi**2 + 2 * lam)

    r1_k1, r1_ff2, r1_aon2 = hi_costs(_ONE)
    r2_k1, r2_ff2, r2_aon2 = hi_costs(Fraction(5, 8))
    r3_k1, r3_ff2, r3_aon2 = hi_costs(Fraction(1, 4))
    assert r1_k1 <= r1_ff2 <= r1_aon2
    assert r2_ff2 == Fraction(53, 5) < r2_k1 == Fraction(11) < r2_aon2 == Fraction(58, 5)
    assert r3_ff2 < r3_aon2 == Fraction(34, 5) < r3_k1 == Fraction(8)

    p_lr, q_lr, m_lr, b_lr = Fraction(1, 2), Fraction(1, 4), 3, Fraction(12)
    assert Fraction(m_lr) / (p_lr - q_lr) == b_lr
    e_2of3 = {ell: sum(hyper_binom_pmf(m_lr, m_lr, ell, p_lr, q_lr)[2:], _Z) for ell in range(4)}
    b_req_na = max(Fraction(m_lr - ell) / (e_2of3[3] - e_2of3[ell]) for ell in (0, 1, 2))
    assert b_req_na == Fraction(96, 11) <= b_lr
    lam_na = Fraction(1, 9)
    cost_na, cost_k1_na = b_req_na * (e_2of3[3] + 3 * lam_na), Fraction(m_lr) * (p_lr + lam_na) / (p_lr - q_lr)
    assert cost_na == Fraction(80, 11) < cost_k1_na == Fraction(22, 3)

    e_tree = {
        ell: sum((x0 * (x1 + (1 - x1) * x2) for x0, x1, x2 in itertools.permutations([p_lr] * ell + [q_lr] * (3 - ell))), _Z) / 6
        for ell in range(4)
    }
    assert e_tree == {0: Fraction(7, 64), 1: Fraction(17, 96), 2: Fraction(13, 48), 3: Fraction(3, 8)}
    ed_tree = 1 + p_lr * (1 + (1 - p_lr))
    b_req_ad = max(Fraction(m_lr - ell) / (e_tree[3] - e_tree[ell]) for ell in (0, 1, 2))
    assert ed_tree == Fraction(7, 4) and b_req_ad == Fraction(192, 17) <= b_lr
    lam_crit = (Fraction(m_lr) * p_lr / (p_lr - q_lr) - b_req_ad * e_tree[3]) / (b_req_ad * ed_tree - Fraction(m_lr) / (p_lr - q_lr))
    lam_ad = Fraction(1, 5)
    cost_ad, cost_k1_ad = b_req_ad * (e_tree[3] + ed_tree * lam_ad), Fraction(m_lr) * (p_lr + lam_ad) / (p_lr - q_lr)
    assert lam_crit == Fraction(5, 22) > Fraction(1, 6) and cost_ad == Fraction(696, 85) < cost_k1_ad == Fraction(42, 5)

    return {
        "passed": True,
        "uncertainty_rhs": str(rhs_unc),
        "peak_bound_checks": peak_checks,
        "russo_abel_checks": russo_checks,
        **psi_stats,
        "regime2_costs": {"ff2": str(r2_ff2), "k1": str(r2_k1), "aon2": str(r2_aon2)},
        "regime3_costs": {"aon2": str(r3_aon2), "k1": str(r3_k1)},
        "low_rel_na_2of3": {"B_req": str(b_req_na), "cost_na": str(cost_na), "cost_k1": str(cost_k1_na)},
        "low_rel_ad_tree": {"B_req": str(b_req_ad), "lam_crit": str(lam_crit), "cost_ad": str(cost_ad), "cost_k1": str(cost_k1_ad)},
    }


def verify_main_thm3() -> dict[str, Any]:
    """Verify Hypergeometric-Binomial TP_2, exact second-difference identity, and 2-constraint IC."""
    norm_cnt = tp2_cnt = d2_cnt = s_shape_cnt = ic2_cnt = 0
    strict_m4_k2_minor: Fraction | None = None
    sweeps = [(m, p, q) for p, q in ((Fraction(4, 5), Fraction(2, 5)), (Fraction(1, 2), Fraction(1, 5))) for m in (3, 4, 5)] + [(3, _ONE, _Z)]

    for m, p, q in sweeps:
        for k in range(1, m + 1):
            tbl = [hyper_binom_pmf(m, k, ell, p, q) for ell in range(m + 1)]
            for pmf in tbl:
                assert sum(pmf, _Z) == 1 and all(v >= 0 for v in pmf)
                norm_cnt += 1
            for l1 in range(m):
                for l2 in range(l1 + 1, m + 1):
                    for s1 in range(k):
                        for s2 in range(s1 + 1, k + 1):
                            minor = tbl[l1][s1] * tbl[l2][s2] - tbl[l1][s2] * tbl[l2][s1]
                            assert minor >= 0
                            tp2_cnt += 1
                            if (m, k, p, q, l1, l2, s1, s2) == (4, 2, Fraction(1, 2), Fraction(1, 5), 1, 3, 0, 2):
                                strict_m4_k2_minor = minor

            sub = [hyper_binom_pmf(m - 2, k - 2, ell, p, q) for ell in range(m - 1)] if k >= 2 else None
            tails = [[sum(tbl[ell][s:], _Z) for ell in range(m + 1)] for s in range(k + 2)]
            for s in range(1, k + 1):
                for ell in range(m - 1):
                    lhs = tails[s][ell + 2] - 2 * tails[s][ell + 1] + tails[s][ell]
                    if k == 1:
                        rhs = _Z
                    else:
                        assert sub is not None
                        p2 = sub[ell][s - 2] if 0 <= s - 2 <= k - 2 else _Z
                        p1 = sub[ell][s - 1] if 0 <= s - 1 <= k - 2 else _Z
                        rhs = Fraction(k * (k - 1), m * (m - 1)) * ((p - q) ** 2) * (p2 - p1)
                    assert lhs == rhs
                    d2_cnt += 1

            for s in range(0, k + 1):
                for alpha in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), _ONE):
                    if s == 0 and alpha == 1:
                        continue
                    ev = [alpha * tails[s][ell] + (1 - alpha) * tails[s + 1][ell] for ell in range(m + 1)]
                    seen_neg = False
                    for ell in range(m - 1):
                        d2_v = ev[ell + 2] - 2 * ev[ell + 1] + ev[ell]
                        if d2_v < 0:
                            seen_neg = True
                        elif d2_v > 0:
                            assert not seen_neg
                    s_shape_cnt += 1
                    if ev[m] > ev[0]:
                        bd = min((ev[m] - ev[0]) / m, ev[m] - ev[m - 1])
                        assert min((ev[m] - ev[ell]) / (m - ell) for ell in range(m)) == bd
                        ic2_cnt += 1

    assert strict_m4_k2_minor == Fraction(273, 4000)
    return {
        "passed": True,
        "pmf_normalizations": norm_cnt,
        "tp2_minors_checked": tp2_cnt,
        "m4_k2_strict_minor": str(strict_m4_k2_minor),
        "second_diff_identities": d2_cnt,
        "s_shape_checked": s_shape_cnt,
        "two_constraint_ic_checked": ic2_cnt,
    }


def verify_main_thm4() -> dict[str, Any]:
    """Verify IC-slack submodularity, exact k=2 Min-Cut, m=5 non-prefix witness, and Partition."""
    c4, r4 = [_ONE, Fraction(2), _ONE, Fraction(3)], [Fraction(1, 4), Fraction(1, 2), Fraction(1, 3), Fraction(3, 5)]
    w4: dict[tuple[int, ...], Fraction] = {(0,): _ONE, (1, 2): Fraction(2), (0, 3): Fraction(3, 2), (0, 1, 3): Fraction(5, 2)}
    g4 = [eval_minpay_ic_slack(c4, r4, w4, t) for t in range(16)]
    assert all(g4[a | b] + g4[a & b] <= g4[a] + g4[b] for a in range(16) for b in range(16))

    c5, r5 = [_ONE, _ONE, Fraction(2), _ONE, Fraction(4)], [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4), Fraction(3, 4), Fraction(1, 2)]
    u5 = [c5[i] / (1 - r5[i]) for i in range(5)]
    assert u5 == [Fraction(4, 3), Fraction(2), Fraction(8, 3), Fraction(4), Fraction(8)] and all(u5[i] < u5[i + 1] for i in range(4))

    w_cut: dict[tuple[int, ...], Fraction] = {
        (0,): Fraction(1, 2), (3,): Fraction(3, 4), (0, 1): Fraction(2),
        (0, 3): Fraction(4, 9), (2, 4): Fraction(16, 3), (3, 4): Fraction(32, 9),
    }
    d_lin = [w_cut.get((i,), _Z) * (1 - r5[i]) - c5[i] for i in range(5)]
    edges: dict[tuple[int, int], Fraction] = {}
    for i, j in itertools.combinations(range(5), 2):
        wij = w_cut.get((i, j), _Z)
        eij = wij * (1 - r5[i]) * (1 - r5[j]) / 2
        assert eij >= 0
        edges[(i, j)] = eij
        d_lin[i] += wij * (1 - r5[i]) * (1 + r5[j]) / 2
        d_lin[j] += wij * (1 - r5[j]) * (1 + r5[i]) / 2
    neg_shift = sum((max(-di, _Z) for di in d_lin), _Z)
    for t_mask in range(32):
        cap_cut = sum((max(d_lin[i], _Z) if (t_mask >> i) & 1 else max(-d_lin[i], _Z) for i in range(5)), _Z)
        cap_cut += sum((eij for (i, j), eij in edges.items() if ((t_mask >> i) & 1) != ((t_mask >> j) & 1)), _Z)
        assert cap_cut == eval_minpay_ic_slack(c5, r5, w_cut, t_mask) + neg_shift

    w_pref: dict[tuple[int, ...], Fraction] = {(0, 2): Fraction(4, 15), (0, 4): Fraction(38, 15), (2, 4): Fraction(112, 15)}
    pref_suf = sorted({(1 << r) - 1 for r in range(6)} | {31 ^ ((1 << r) - 1) for r in range(6)})
    assert sum(w_pref.values(), _Z) == Fraction(154, 15) and len(pref_suf) == 10
    assert all(eval_minpay_ic_slack(c5, r5, w_pref, 31 ^ eff) >= 0 for eff in pref_suf)
    assert eval_minpay_ic_slack(c5, r5, w_pref, 31 ^ 23) == Fraction(-1) < 0

    y_dual: dict[int, Fraction] = {0: Fraction(8, 9), 5: Fraction(4, 9), 23: Fraction(2, 3)}
    assert sum((yv * sum((c5[i] for i in range(5) if not ((s >> i) & 1)), _Z) for s, yv in y_dual.items()), _Z) == Fraction(34, 3) > Fraction(154, 15)
    all_le2 = [()] + [(i,) for i in range(5)] + list(itertools.combinations(range(5), 2))
    assert len(all_le2) == 16
    tight_pairs = 0
    for aset in all_le2:
        lhs = sum((yv * (1 - math.prod((r5[i] for i in aset if not ((s >> i) & 1)), start=_ONE)) for s, yv in y_dual.items()), _Z)
        assert lhs <= 1
        tight_pairs += int(len(aset) == 2 and lhs == 1)
    assert tight_pairs == 9

    w_full: dict[tuple[int, ...], Fraction] = {(0, 1): Fraction(2), (0, 3): Fraction(4, 9), (2, 4): Fraction(16, 3), (3, 4): Fraction(32, 9)}
    full_slacks = [eval_minpay_ic_slack(c5, r5, w_full, sh) for sh in range(1, 32)]
    assert sum(w_full.values(), _Z) == Fraction(34, 3) and len(full_slacks) == 31 and min(full_slacks) == 0

    part_results: list[dict[str, Any]] = []
    for arr, a1, a2 in (([1, 2, 3], (0, 1), (2,)), ([2, 3, 5, 6], (0, 3), (1, 2))):
        n, half = len(arr), sum(arr) // 2
        assert sum(arr[i] for i in a1) == half == sum(arr[i] for i in a2)
        eps, tau = Fraction(1, 4 * (half**3)), Fraction(16 * half * half, 8 * half * half - 1)
        slacks = [eval_minpay_ic_slack([eps * a for a in arr], [1 - eps * a for a in arr], {a1: tau / 2, a2: tau / 2}, sh) for sh in range(1, 1 << n)]
        assert min(slacks) >= 0
        part_results.append({"kind": "YES", "arr": arr, "H": half, "tau": str(tau), "ic_checked": len(slacks)})

    for arr in ([2, 4, 8], [2, 2, 2, 4]):
        n, half = len(arr), sum(arr) // 2
        eps, tau = Fraction(1, 4 * (half**3)), Fraction(16 * half * half, 8 * half * half - 1)
        rho, max_det = [1 - eps * a for a in arr], _Z
        for mask in range(1, 1 << n):
            sub = [i for i in range(n) if (mask >> i) & 1]
            if sum(arr[i] for i in sub) <= half:
                det = 1 - math.prod((rho[i] for i in sub), start=_ONE)
                assert sum(arr[i] for i in sub) <= half - 1 and det <= eps * (half - 1)
                max_det = max(max_det, det)
        lb_no = Fraction(2 * half, half - 1)
        assert (2 * half * eps) / max_det >= lb_no > tau
        part_results.append({"kind": "NO", "arr": arr, "H": half, "tau": str(tau), "lb_no": str(lb_no)})

    return {
        "passed": True,
        "submodularity_pairs_checked": 256,
        "mincut_subsets_checked": 32,
        "m5_k2_w_pref": "154/15",
        "m5_k2_opt_full": "34/3",
        "m5_k2_dual_subsets_checked": 16,
        "m5_k2_full_primal_ic_checked": 31,
        "partition_witnesses": part_results,
    }


def verify_nonvacuity(t1: dict[str, Any], t2: dict[str, Any], t3: dict[str, Any], t4: dict[str, Any]) -> dict[str, Any]:
    w1 = next(r for r in t1["adaptivity_gap_rows"] if r["delta"] == "1/100")
    p_yes = next(r for r in t4["partition_witnesses"] if r["arr"] == [1, 2, 3])
    p_no = next(r for r in t4["partition_witnesses"] if r["arr"] == [2, 4, 8])
    assert (w1["B_ad"], w1["B_na_lb"], w1["ratio_lb"]) == ("75/74", "150/101", "148/101")
    assert t2["low_rel_na_2of3"]["cost_na"] == "80/11" and t2["low_rel_ad_tree"]["cost_ad"] == "696/85"
    assert t3["m4_k2_strict_minor"] == "273/4000"
    assert t4["m5_k2_w_pref"] == "154/15" and t4["m5_k2_opt_full"] == "34/3"
    assert p_yes["tau"] == "144/71" and p_no["tau"] == "784/391" and p_no["lb_no"] == "7/3"
    return {
        "passed": True,
        "witness_count": 5,
        "witnesses": {
            "NV1_adaptivity_delta_1_100": w1,
            "NV2_low_rel_reversal": {"na": t2["low_rel_na_2of3"], "ad": t2["low_rel_ad_tree"]},
            "NV3_tp2_m4_k2_strict_minor": t3["m4_k2_strict_minor"],
            "NV4_nonprefix_m5_k2": {"w_pref": "154/15", "opt_full": "34/3"},
            "NV5_partition_yes_no": {"yes_123": p_yes["tau"], "no_248_lb": p_no["lb_no"], "no_248_tau": p_no["tau"]},
        },
    }


def _strip_lean_comments_and_strings(src: str) -> str:
    out, i, n, depth, in_line = [], 0, len(src), 0, False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "-" and nxt == "-":
            in_line = True
            out.append("  ")
            i += 2
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def audit_lean_manifest(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Audit all 12 acyclic declaration modules, thin root barrel, Statement purity, and toolchain."""
    violations: list[str] = []
    seen_mods: set[str] = set()
    tot_lines = tot_bytes = tot_src = tot_kthm = tot_ni = tot_int = tot_decls = max_lines = 0
    stmt_info: dict[str, Any] = {}
    sha16_map: dict[str, str] = {}

    for spec in MODULE_MANIFEST:
        fp = repo_root / spec.rel_path
        if not fp.is_file():
            violations.append(f"Missing module: {spec.rel_path}")
            continue
        raw = fp.read_bytes()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        sha = hashlib.sha256(raw).hexdigest()
        code = _strip_lean_comments_and_strings(text)
        sha16_map[spec.module] = sha[:16]
        src_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
        imps = [
            ln.strip().split()[-1]
            for ln in code.splitlines()
            if re.match(r"^(?:public\s+)?import\s+\S+", ln.strip())
        ]
        m_imps = [x for x in imps if x.startswith("Mathlib.")]
        l_imps = tuple(x for x in imps if x.startswith("AuditedMultitask."))
        bad_kw = [kw for kw in FORBIDDEN_LEAN_KEYWORDS if re.search(rf"\b{kw}\b", code)]

        if len(lines) != spec.lines:
            violations.append(f"{spec.rel_path}: lines {len(lines)} != {spec.lines}")
        if len(raw) != spec.bytes_len:
            violations.append(f"{spec.rel_path}: bytes {len(raw)} != {spec.bytes_len}")
        if sha != spec.sha256:
            violations.append(f"{spec.rel_path}: sha256 {sha} != {spec.sha256}")
        if src_thms != spec.src_thms:
            violations.append(f"{spec.rel_path}: src_thms {src_thms} != {spec.src_thms}")
        if len(m_imps) != spec.mathlib_imps:
            violations.append(f"{spec.rel_path}: mathlib_imps {len(m_imps)} != {spec.mathlib_imps}")
        if l_imps != spec.local_imps:
            violations.append(f"{spec.rel_path}: local_imps {l_imps} != {spec.local_imps}")
        if not set(l_imps).issubset(seen_mods):
            violations.append(f"{spec.rel_path}: non-acyclic import {set(l_imps) - seen_mods}")
        if bad_kw:
            violations.append(f"{spec.rel_path}: forbidden keywords {bad_kw}")
        for sym in spec.key_symbols:
            if not re.search(rf"\b{re.escape(sym)}\b", code):
                violations.append(f"{spec.rel_path}: missing symbol {sym}")

        if spec.filename == "Statement.lean":
            math_only = all(x.startswith("Mathlib.") for x in imps) and not l_imps
            bad_stmt = [tok for tok in STATEMENT_FORBIDDEN_TOKENS if re.search(rf"\b{tok}\b", code)]
            if not math_only or bad_stmt or src_thms != 0:
                violations.append(f"{spec.rel_path}: statement purity failure ({bad_stmt})")
            stmt_info = {
                "lines": len(lines),
                "bytes": len(raw),
                "sha256": sha,
                "import_count": len(imps),
                "mathlib_only_imports": math_only,
                "forbidden_statement_tokens": bad_stmt,
                "zero_proofs": src_thms == 0,
            }

        seen_mods.add(spec.module)
        tot_lines += len(lines)
        tot_bytes += len(raw)
        tot_src += src_thms
        tot_kthm += spec.kernel_thms
        tot_ni += spec.non_internal_decls
        tot_int += spec.internal_thms
        tot_decls += spec.total_decls
        max_lines = max(max_lines, len(lines))

    barrel_fp = repo_root / EXPECTED_BARREL_REL
    b_raw = barrel_fp.read_bytes()
    b_lines = b_raw.decode("utf-8").splitlines()
    b_sha = hashlib.sha256(b_raw).hexdigest()
    b_code = _strip_lean_comments_and_strings(b_raw.decode("utf-8"))
    if len(b_lines) != EXPECTED_BARREL_LINES or len(b_raw) != EXPECTED_BARREL_BYTES or b_sha != EXPECTED_BARREL_SHA256:
        violations.append(f"{EXPECTED_BARREL_REL}: barrel metadata mismatch")
    if re.search(r"\b(?:def|theorem|lemma|structure|inductive|axiom|sorry)\b", b_code):
        violations.append(f"{EXPECTED_BARREL_REL}: barrel must contain zero declarations")

    tc = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != EXPECTED_TOOLCHAIN:
        violations.append(f"lean-toolchain {tc!r} != {EXPECTED_TOOLCHAIN!r}")

    manifest = json.loads((repo_root / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest.get("name") != EXPECTED_PACKAGE_NAME:
        violations.append(f"lake-manifest name {manifest.get('name')!r} != {EXPECTED_PACKAGE_NAME!r}")
    mathlib_entry = next((p for p in manifest.get("packages", []) if p.get("name") == "mathlib"), {})
    if mathlib_entry.get("rev") != EXPECTED_MATHLIB_REV or mathlib_entry.get("inputRev") != "v4.36.0":
        violations.append(f"mathlib manifest mismatch: {mathlib_entry}")

    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(MODULE_MANIFEST),
        "total_lines": tot_lines,
        "total_bytes": tot_bytes,
        "barrel_lines": len(b_lines),
        "barrel_bytes": len(b_raw),
        "barrel_sha256": b_sha,
        "max_module_lines": max_lines,
        "total_src_theorems": tot_src,
        "total_kernel_theorems": tot_kthm,
        "total_non_internal_declarations": tot_ni,
        "total_internal_theorems": tot_int,
        "total_kernel_declarations": tot_decls,
        "statement_sha256": EXPECTED_STATEMENT_SHA256,
        "master_sha256": EXPECTED_MASTER_SHA256,
        "module_sha16": sha16_map,
        "statement_module_purity": stmt_info,
        "mathlib_manifest": {"rev": mathlib_entry.get("rev"), "inputRev": mathlib_entry.get("inputRev")},
    }


def verify_all(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run all 5 exact zero-error checks and the 12-module static Lean manifest audit."""
    t0 = time.perf_counter()
    t1, t2, t3, t4 = verify_main_thm1(), verify_main_thm2(), verify_main_thm3(), verify_main_thm4()
    nv = verify_nonvacuity(t1, t2, t3, t4)
    lean = audit_lean_manifest(repo_root)
    checks = {
        "MainThm1_PoSep_AdaptGap_FailFast": {"status": "PASS", **t1},
        "MainThm2_Uncertainty_Russo_Phase": {"status": "PASS", **t2},
        "MainThm3_TP2_Delta2_TwoConstraint": {"status": "PASS", **t3},
        "MainThm4_Submod_MinCut_NonPrefix_Partition": {"status": "PASS", **t4},
        "NonVacuity_5_Witnesses": {"status": "PASS", **nv},
    }
    passed = all(v["passed"] is True for v in checks.values()) and lean["passed"] is True
    return {
        "status": "PASS" if passed else "FAIL",
        "passed": passed,
        "max_abs_error": "0",
        "lean_static_audit": lean,
        "checks": checks,
        "wall_time_sec": round(time.perf_counter() - t0, 3),
        "scope": PRIMARY_SOURCE_SCOPE,
    }


def main() -> int:
    report = verify_all()
    print(json.dumps(report, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
