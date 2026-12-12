"""Standalone pytest verification suite for AuditedMultitask (AMC-VB)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_audited_multitask import (  # noqa: E402
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    binom_mode_peak,
    hyper_binom_pmf,
    verify_all,
)

ALLOWED_ENGINE_IMPORTS = frozenset({
    "__future__", "dataclasses", "fractions", "hashlib", "itertools",
    "json", "math", "pathlib", "re", "time", "typing",
})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 5 exact zero-error checks and the 12-module static Lean manifest audit."""
    return verify_all()


def test_01_pure_stdlib_ast_isolation() -> None:
    """Confirm verify_audited_multitask.py imports strictly from the Python standard library."""
    fp = VERIFY_DIR / "verify_audited_multitask.py"
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_12_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, acyclic DAG, and zero-proof Statement.lean."""
    assert len(MODULE_MANIFEST) == 12
    assert len(MASTER_THEOREMS) == 7
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 12
    assert lean["total_lines"] == 12_089
    assert lean["total_bytes"] == 636_230
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 1_892
    assert lean["total_src_theorems"] == 257
    assert lean["total_kernel_theorems"] == 267
    assert lean["total_non_internal_declarations"] == 447
    assert lean["total_internal_theorems"] == 949
    assert lean["total_kernel_declarations"] == 1_570
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["import_count"] == 9
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_posep_adaptgap_failfast(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1 PoSep = k, I(delta) adaptivity separation, and fail-fast savings."""
    c1 = report["checks"]["MainThm1_PoSep_AdaptGap_FailFast"]
    assert c1["status"] == "PASS" and c1["passed"] is True
    w100 = next(r for r in c1["adaptivity_gap_rows"] if r["delta"] == "1/100")
    assert (w100["B_ad"], w100["B_na_lb"], w100["ratio_lb"]) == ("75/74", "150/101", "148/101")
    assert c1["failfast_opt_order"] == [2, 0, 3, 1]


def test_04_main_thm2_uncertainty_russo_phase(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2 Uncertainty Principle, Russo-Abel, 18/18 Psi, and 3-regime phase."""
    c2 = report["checks"]["MainThm2_Uncertainty_Russo_Phase"]
    assert c2["status"] == "PASS" and c2["passed"] is True
    assert c2["uncertainty_rhs"] == "47"
    assert c2["interior_barycentric_checked"] == 10
    assert c2["total_barycentric_checked"] == 18
    assert c2["regime2_costs"] == {"ff2": "53/5", "k1": "11", "aon2": "58/5"}
    assert c2["low_rel_na_2of3"]["cost_na"] == "80/11"
    assert c2["low_rel_ad_tree"]["lam_crit"] == "5/22"
    assert c2["low_rel_ad_tree"]["cost_ad"] == "696/85"
    assert binom_mode_peak(4, Fraction(1, 2)) == Fraction(3, 8)


def test_05_main_thm3_tp2_delta2_two_constraint(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3 Hypergeometric-Binomial TP_2, Delta^2, and 2-constraint IC."""
    c3 = report["checks"]["MainThm3_TP2_Delta2_TwoConstraint"]
    assert c3["status"] == "PASS" and c3["passed"] is True
    assert c3["m4_k2_strict_minor"] == "273/4000"
    assert c3["tp2_minors_checked"] >= 1000
    assert c3["second_diff_identities"] >= 200
    assert hyper_binom_pmf(4, 2, 2, Fraction(1, 2), Fraction(1, 5)) == [
        Fraction(83, 200), Fraction(47, 100), Fraction(23, 200),
    ]


def test_06_main_thm4_submod_mincut_nonprefix_partition(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4 submodularity, k=2 Min-Cut, m=5 non-prefix, and Partition."""
    c4 = report["checks"]["MainThm4_Submod_MinCut_NonPrefix_Partition"]
    assert c4["status"] == "PASS" and c4["passed"] is True
    assert c4["submodularity_pairs_checked"] == 256
    assert c4["mincut_subsets_checked"] == 32
    assert c4["m5_k2_w_pref"] == "154/15"
    assert c4["m5_k2_opt_full"] == "34/3"
    assert len(c4["partition_witnesses"]) == 4


def test_07_nonvacuity_and_json_report(report: dict[str, Any]) -> None:
    """Verify all 5 NonVacuity witnesses and JSON-serializable 0-error summary report."""
    nv = report["checks"]["NonVacuity_5_Witnesses"]
    assert nv["status"] == "PASS" and nv["passed"] is True
    assert nv["witness_count"] == 5
    assert report["status"] == "PASS"
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    decoded = json.loads(json.dumps(report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
