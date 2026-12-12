# Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions, Adaptivity Separations, and Complexity Dichotomies

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Palomar Challenge: 273 lines (Mathlib-only)](https://img.shields.io/badge/Palomar%20Challenge-273%20lines%20(Mathlib--only)-blueviolet)](Challenge.lean)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25028336.svg)](https://doi.org/10.5281/zenodo.25028336)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions, Adaptivity Separations, and Complexity Dichotomies**
> Yoon-Jong Lee (2026) — Standalone original study conservatively extending Dütting–Ezra–Feldman–Kesselheim (FOCS 2021 / *SICOMP*, [`arXiv:2109.14260v2`](https://arxiv.org/abs/2109.14260)), Saig–Garbuz–Procaccia–Talgam-Cohen–Tucker-Foltz (ICML 2026, [`arXiv:2603.17212v2`](https://arxiv.org/abs/2603.17212)), and Saig–Talgam-Cohen–Tolkowsky (Dec 2026, [`arXiv:2612.06008v1`](https://arxiv.org/abs/2612.06008)).

- **Palomar Entry Surface (`palomar` branch):** [`Challenge.lean`](Challenge.lean) (`273` lines, `9` explicit Mathlib-only imports, `11` purely original compared theorems) · [`Solution.lean`](Solution.lean) · [`comparator.json`](comparator.json) · [`formalization.yaml`](formalization.yaml)
- **Full Repository Development:** `12` acyclic Lean 4.36.0 `module` files in [`AuditedMultitask/`](AuditedMultitask/) (`12,089` lines + `24`-line zero-declaration thin root barrel `AuditedMultitask.lean` = `12,113` lines; `257` source / `267` kernel theorems; `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats`), fail-closed audit scripts (`scripts/check_axioms.lean`, `scripts/specification_checks.lean`), pure-stdlib exact Python verifier (`verify/`), and full manuscript ([`paper/Main.tex`](paper/Main.tex) / [`paper/Main.pdf`](paper/Main.pdf)).
- **Archival Release (`main` / `v1.0.0`, preserved immutable):** Zenodo Concept DOI [`10.5281/zenodo.25028336`](https://doi.org/10.5281/zenodo.25028336) · Version DOI `v1.0.0` [`10.5281/zenodo.25028337`](https://doi.org/10.5281/zenodo.25028337).

---

## 1. Research Motivation, Literature Context & Audience

Delegating multiple binary-effort tasks to an autonomous AI system or strategic contractor creates a fundamental tension between **bundling** (linking payments across tasks to amplify statistical power against shirking) and **verification bottlenecks** (only a capacity-constrained or costly subset of task outcomes can be audited, and contractual transfers face a finite per-outcome cap $B$). Prior contract theory established three foundations:

1. **Dütting, Ezra, Feldman, and Kesselheim (FOCS 2021 / *SICOMP*, `arXiv:2109.14260v2`):** Combinatorial contracts with binary-effort action subsets, additive costs, and limited liability.
2. **Saig, Garbuz, Procaccia, Talgam-Cohen, and Tucker-Foltz (ICML 2026, `arXiv:2603.17212v2`):** Costly single-task adaptive inspection for AI delegation, showing that unbounded transfers under Cost-of-Monitoring-Inclusive (CoMI) objectives destroy Stackelberg equilibrium existence (Theorem 5.1) and posing multi-round/budgeted inspection as open directions (Section 7).
3. **Saig, Talgam-Cohen, and Tolkowsky (Dec 2026, `arXiv:2612.06008v1`):** Free full-observation multitask contracts ($k = m, v = 0$) realizing the value of bundling via All-or-Nothing / threshold contracts, highlighting sequential adaptive multitask delegation as an open direction (Section 1.1).

**Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)** conservatively extends these anchors with downward-closed audit families $\mathcal{F} \subseteq 2^K$, additive verification costs $v_i \ge 0$, finite transfer caps $0 \le t \le B$, and randomized adaptive decision trees `AuditTree m` statically forbidding repeated task queries along any path (`i ∉ visited`). These results are of direct interest to researchers in **algorithmic game theory (`cs.GT`)**, **economic theory / contract design (`econ.TH`)**, **combinatorial optimization (`cs.DS`, `90C27`)**, and **formal verification**.

---

## 2. Palomar Compared Theorems (`Challenge.lean` & `comparator.json`)

To keep the trusted human-audit surface concise (`273` lines, `18,444` bytes, `9` explicit Mathlib-only imports) and strictly original, [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) expose **11 purely original headline theorems** spanning two focused result groups, proved verbatim by [`Solution.lean`](Solution.lean):

| # | Compared Declaration (`AuditedMultitask.*`) | Exact Statement & Proof Mechanism | Proving Module |
| :-: | :--- | :--- | :--- |
| 1 | `mainTheorem1a` | Universal `B = ∞` adaptive-to-non-adaptive `Min-Pay` collapse: every valid nonnegative full-effort-IC `AuditTree` maps via division-free leaf likelihood-ratio telescoping to `MinPayLPFeasible w` with identical expected pay, and every feasible `w` lifts to an AoN `NonAdaptiveContract` | `AuditedMultitask.Core` |
| 2 | `mainTheorem1c_adaptivity_gap` | Strict finite-`B` adaptivity separation (`m = 3, k = 2`): for all `δ ∈ (0, 1/8)` on `I(δ)`, depth-2 adaptive tree achieves `B_ad ≤ 3/(3 - 4δ)` while an explicit 3-line Farkas dual forces `B_na ≥ 3/(2(1 + δ))` (ratio `→ 3/2`) | `AuditedMultitask.AdaptGap` |
| 3 | `uncertainty_principle` | Universal Budget–Verification Uncertainty Principle: `∑ v_i c_i / (p_i - q_i) ≤ B · E_K[auditCost]` over all valid `B`-bounded adaptive trees via `auditProb` decomposition and single-shirk telescoping | `AuditedMultitask.Core` |
| 4 | `finite_budget_equilibrium_attainment` | Global Stackelberg equilibrium attainment: any feasible finite-`B` (`B > 0`) adaptive contract problem attains its minimum total cost `Tstar` over all randomized `AuditTree m` via reduction to the compact polytope on finite `DetBinTree m m` | `AuditedMultitask.Core` |
| 5 | `adaptive_k1_optimal_of_bellman` | Regime I (`p + q ≥ 1, λ ≥ pq/(1 - q)`) and unconditional (`λ ≥ pq/(p - q)`) global optimality of `k = 1` over ALL valid `B`-bounded adaptive trees via Bellman `(bellmanJ, bellmanI)` nonnegativity (`∀ B > 0`) | `AuditedMultitask.PhaseMain` |
| 6 | `regime2_nonAdapt_lower` | Regime II (`p + q ≥ 1, λ ≥ pq/(2 - p - q)`) global optimality of `k = 1` over ALL valid `B`-bounded non-adaptive contracts (arbitrary batch sizes) via `Ψ_{k,s}` and 10 barycentric Bernstein certificates (`∀ B > 0`) | `AuditedMultitask.PhaseMain` |
| 7 | `regime2_adaptive_strict_witness` | Regime II (`p + q ≥ 1, λ < pq/(1 - q), m ≥ 2, B ≥ mc/(p - q)`) strict adaptive fail-fast `k = 2` tree witness strictly beating `k1Cost` | `AuditedMultitask.PhaseMain` |
| 8 | `regime3_nonAdapt_strict_witness` | Regime III (`p + q ≥ 1, λ < pq/(2 - p - q), m ≥ 2, B ≥ mc/(p - q)`) strict non-adaptive `k = 2` AoN witness strictly beating `k1Cost` | `AuditedMultitask.PhaseMain` |
| 9 | `hyperBinomPMF_tp2` | Division-free Hypergeometric-Binomial `TP_2` (MLRP) via Binomial `PF_2` and Cauchy–Binet for all `0 ≤ k ≤ m, 0 ≤ q ≤ p ≤ 1` (including `q = 0, p = 1, k = 0`) | `AuditedMultitask.TP2` |
| 10 | `threshold_optimality_3a` | Universal randomized `k`-audit threshold `(s, α)` optimality for `Min-Budget` & `Budgeted Min-Pay` across all `1 ≤ k ≤ m` (including `p = 1`) via symmetrization and `TP_2` mass shifting | `AuditedMultitask.TP2` |
| 11 | `two_constraint_reduction_3b` | Exact 2-constraint IC reduction (`S = ∅` and single-task shirk `S = K \ {i}`) for all `1 ≤ k ≤ m` and randomized thresholds `(s, α)` via the guarded second-difference identity and convex-then-concave tail profile | `AuditedMultitask.TwoConstraint` |

### Exact Domain-Guard & Scope Notes

- **Uniform domain hypotheses:** `_hB : 0 ≤ B` in `uncertainty_principle`, `_hI`/`_hF`/`_hv` in `finite_budget_equilibrium_attainment`, and `_hCvalid` in `two_constraint_reduction_3b` are standard domain guards retained in the theorem statements even where the algebraic proof does not consume them directly (`T.Valid F` together with `T.BoundedPay B` already implies `0 ≤ B`, and `IsThresholdContract k B s α C` with `0 ≤ B` already fixes `μ` supported on `|A| = k` and nonnegative `t` on that support).
- **Spot-audit baseline domain:** `adaptive_k1_optimal_of_bellman` and `regime2_nonAdapt_lower` hold for every `B > 0`; `regime2_adaptive_strict_witness` and `regime3_nonAdapt_strict_witness` assume `B ≥ m c / (p - q)` (the exact feasibility threshold for the `k = 1` benchmark) and `m ≥ 2`.
- **Finite-branching trees vs. Borel measures:** `AuditTree m` (`WType`) covers all finite-branching randomized adaptive trees of depth `≤ m`; because `DetBinTree m m` is finite, Carathéodory extension to arbitrary Borel probability measures over finite-depth policies is noted transparently in prose.

---

## 3. Full Repository Results Outside `comparator.json`

Beyond the 11 compared declarations in `Challenge.lean`, the full 12-module repository (`AuditedMultitask/Statement.lean` + `AuditedMultitask/Master.lean`) also formally proves (with zero `sorry` and standard axioms only):

- **Classical-anchor baselines (`FoundationSpec` `F1`–`F5`, `Core.lean`, `PoSep.lean`):** `obsProb` normalization, non-adaptive-to-tree embedding, exact `k = m` recovery of A3 / Laux (2001) `mc / (1 - ρ^m)`, general `SeparableAuditContract` optima, and Mitten (1960) / Simon–Kadane (1975) adjacent-swap rule.
- **Additional AMC-VB results (`PoSep.lean`, `Russo.lean`, `PhaseMain.lean`, `Complexity.lean`, `NonVacuity.lean`):** Exact `PoSep_MinPay(m, k) = PoSep_MinBudget(m, k) = k`, universal `≤ k` finite-`B` adaptivity gap upper bound, fail-fast sequential AoN savings `v ∑_{r < k} p^r`, Stirling-free binomial peak `b*(n, p) ≤ 2 / √(n p (1 - p) + 1)` and Russo–Abel/TV `Min-Budget` barrier, `m`-independent AoN batch cap `K_0` and low-reliability `(1/2, 1/4)` reversal witnesses, IC-slack submodularity, exact `k = 2` `s`-`t` Min-Cut identity, `m = 5, k = 2` non-prefix witness (`154/15 < 34/3`), exact `HasPartition ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)` NP-hardness equivalence, and concrete witnesses `NV1–NV5`.

---

## 4. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_audited_multitask.py`](verify/verify_audited_multitask.py) (`verify/test_verify.py`, `7` pytest tests, `< 1s`) uses **100% Python 3.10+ standard library only** (`fractions.Fraction` and arbitrary-precision integers, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis exploration (not shipped as proof evidence), numerical linear programming (SciPy/NumPy) and symbolic algebra (SymPy) were used solely as heuristic candidate search to discover Farkas duals and Bernstein polynomial decompositions prior to exact rational verification.

---

## 5. Open Boundaries Preserved

The following four questions remain **open** and are not claimed:

1. **Complexity of uniform-capacity $`\lvert A \rvert \le k`$ heterogeneous `Min-Pay` when $`k = \Theta(m)`$ is part of the input.**
2. **Exact worst-case `Min-Budget` adaptivity gap $`\sup B_{\mathrm{na}} / B_{\mathrm{ad}}`$ for $`k \ge 3`$** (proved in $`[3/2, 2]`$ at $`k = 2`$ and $`\le k`$ generally).
3. **Closed-form expression for the low-reliability ($`p + q < 1`$) adaptive anti-bundling threshold $`\lambda^*_{\mathrm{adapt}}(p, q)`$.**
4. **Correlated / MMLRP task outcomes beyond independence under verification bottlenecks $`k < m`$.**

---

## 6. Repository Layout (`palomar` Branch)

```text
audited-multitask-contracts/
├── Challenge.lean                    # Palomar Mathlib-only Challenge (273L, 11 compared thms)
├── Solution.lean                     # Palomar Solution re-exporting AuditedMultitask (10L)
├── comparator.json                   # Comparator config (11 purely original theorems, enable_nanoda)
├── AuditedMultitask.lean             # Thin 0-declaration root barrel (24L)
├── AuditedMultitask/                 # 12 acyclic Lean 4.36.0 module files (12,089L total)
│   ├── Statement.lean                # Proof-free Mathlib-only full spec (795L, 0 user thms)
│   ├── Core.lean                     # Leaf LR, Thm 1a, Uncertainty & DetBinTree compactness (1,594L)
│   ├── PoSep.lean                    # Separable F4, A3 F3, PoSep=k, fail-fast & Mitten F5 (1,357L)
│   ├── AdaptGap.lean                 # Thm 1c I(delta) adaptivity gap -> 3/2 & NV1 (451L)
│   ├── Russo.lean                    # Stirling-free peak, unimodality & Russo-Abel/TV Thm 2b (1,322L)
│   ├── PhaseBase.lean                # Potential Psi_{k,s}, 10 barycentric certs & induction (841L)
│   ├── PhaseMain.lean                # Bellman (J,I), 3-regime phase diagram & reversals Thm 2c (1,527L)
│   ├── TP2.lean                      # Cauchy-Binet PF_2/TP_2 & threshold optimality Thm 3a (1,892L)
│   ├── TwoConstraint.lean            # Guarded Delta^2 & 2-constraint IC reduction Thm 3b (706L)
│   ├── Complexity.lean               # Submodularity, k=2 Min-Cut, m=5 witness & Partition Thm 4 (1,176L)
│   ├── NonVacuity.lean               # Concrete witnesses NV1-NV5 & supplementary checks (287L)
│   └── Master.lean                   # All 6 headline specs & master theorem (141L)
├── scripts/
│   ├── check_axioms.lean             # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean     # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_audited_multitask.py   # Pure-stdlib exact Fraction verifier (max_abs_error = 0)
│   ├── test_verify.py                # 7 pytest verification checks (< 1s)
│   └── requirements.txt              # Zero external runtime dependencies
├── paper/Main.{tex,pdf}              # Archival v1.0.0 standalone manuscript (immutable)
├── .github/workflows/
│   ├── verify.yml                    # Archival CI workflow (unchanged from main)
│   └── palomar-preflight.yml         # Official Palomar Mechanical Preflight workflow
├── formalization.yaml                # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                   # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff / lakefile.toml / lake-manifest.json / lean-toolchain / LICENSE
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `AuditedMultitask/Statement.lean` and `Challenge.lean` against the canonical anchors (`arXiv:2109.14260v2`, `arXiv:2603.17212v2`, `arXiv:2612.06008v1`), prior-art attribution, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel (plus `con-ron` and `NanoDa` via Palomar Comparator) against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks.

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
