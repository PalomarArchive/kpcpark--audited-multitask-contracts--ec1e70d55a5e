# Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions, Adaptivity Separations, and Complexity Dichotomies

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (789 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(789%20lines)-blueviolet)](AuditedMultitask/Statement.lean)
[![Verify CI](https://github.com/kpcpark/audited-multitask-contracts/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/audited-multitask-contracts/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25028336.svg)](https://doi.org/10.5281/zenodo.25028336)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`12,017` lines across `12` strictly acyclic declaration modules plus `22`-line zero-declaration thin root barrel `AuditedMultitask.lean` = `12,039` total lines in independent namespace `AuditedMultitask`; `257` source theorems / `267` non-internal kernel theorems / `1,570` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` non-module-system warnings; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `AuditedMultitask.Statement`, Tier 1a/1b computability audit on `43` definitions [`6` strictly choice-free inside `[propext, Quot.sound]`, `37` under standard three axioms], Tier 2 audit on `75` principal theorems across all `11` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 compiler-override & `unsafe` source guard across all `13` exported `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`AuditedMultitask/Statement.lean`](AuditedMultitask/Statement.lean) (`789` lines, Mathlib-only imports; mapped 1:1 to canonical anchors and the manuscript in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **pure Python 3.10+ standard-library** exact verification suite (`verify/verify_audited_multitask.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof standalone original manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml`).

> **Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions, Adaptivity Separations, and Complexity Dichotomies**
> Yoon-Jong Lee (2026) — Standalone original study conservatively extending Dütting–Ezra–Feldman–Kesselheim (FOCS 2021 / *SICOMP*, [`arXiv:2109.14260v2`](https://arxiv.org/abs/2109.14260)), Saig–Garbuz–Procaccia–Talgam-Cohen–Tucker-Foltz (ICML 2026, [`arXiv:2603.17212v2`](https://arxiv.org/abs/2603.17212)), and Saig–Talgam-Cohen–Tolkowsky (Dec 2026, [`arXiv:2612.06008v1`](https://arxiv.org/abs/2612.06008)).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25028336`](https://doi.org/10.5281/zenodo.25028336)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25028337`](https://doi.org/10.5281/zenodo.25028337)
- **Repository:** [`kpcpark/audited-multitask-contracts`](https://github.com/kpcpark/audited-multitask-contracts)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex))
- **Proof-free specification & audit map:** [`AuditedMultitask/Statement.lean`](AuditedMultitask/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions accurately capture the AMC-VB model and recover the canonical contract-theory anchors. Inspect the single proof-free file **[`AuditedMultitask/Statement.lean`](AuditedMultitask/Statement.lean)** (`789` lines) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and implicit conventions):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `AuditedMultitask/Statement.lean` declares `9` explicit `import Mathlib.*` lines (`L1–L9`; `11` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`3,791` transitive external/toolchain modules, `0` other `AuditedMultitask.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`27` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `131` non-internal / `203` total kernel declarations.
2. **Model fidelity & conservative extension of A1/A2/A3:** Independent binary-effort, binary-outcome tasks `MultitaskInstance m` ($`c_i > 0, 0 \le q_i < p_i \le 1`$, $`\rho_i = q_i / p_i`$) with downward-closed audit family $`\mathcal{F} \subseteq 2^K`$ (uniform $`\mathcal{F}_k`$ and budget $`\mathcal{F}_V`$), additive audit costs $`v_i \ge 0`$, transfer cap $`0 \le t \le B`$, and finite-branching randomized adaptive decision trees `AuditTree m` statically forbidding repeated task queries along any path (`i ∉ visited`). Setting $`k = m, v = 0`$ recovers A3 verbatim (`FoundationSpec (F3)`), and classical baselines (Laux 2001, general separable optima, Mitten 1960 / Simon–Kadane 1975) are isolated in `FoundationSpec`.
3. **Fail-closed kernel, computability & source audit (`scripts/check_axioms.lean`):**
   - **Compile-time specification locks:** definitional equality between `auditedMultitaskMasterSpec` (`AuditedMultitask/Master.lean`) + all `6` sub-specification theorems and the `: Prop` specs in `AuditedMultitask/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `AuditedMultitask.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`37` defs) & Tier 1b (`6` defs):** `43` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `6` (`detBinTreeZeroEquiv`, `detBinTreeSuccEquiv`, `partYes3`, `partNo3`, `partYes4`, `partNo4`) are strictly free of `Classical.choice` (`[propext, Quot.sound]`, `5` with `[]`), while `37` model/tree/combinatorial builders use standard `[propext, Classical.choice, Quot.sound]` via erased Mathlib proof fields.
   - **Tier 2 (`75` theorems):** principal theorems spanning all `11` proof modules inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 (`13` `.lean` files):** strips comments/strings/raw strings/char literals and rejects `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp` (enforced in both `scripts/check_axioms.lean` and `.github/workflows/verify.yml`), followed by `scripts/specification_checks.lean` and required sequential `lake env leanchecker -v` `.olean` replay.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Foundation (`F1`–`F5`)** | `obsProb` normalization, non-adaptive-to-tree embedding, exact $`k = m`$ recovery of A3 & Laux (2001) $`\frac{mc}{1-\rho^m}`$, general `SeparableAuditContract` optima $`\sum \frac{c_i}{1-\rho_i}`$ and $`\sum \frac{c_i}{p_i-q_i}`$, and Mitten (1960) / Simon–Kadane (1975) adjacent-swap rule $`v_i(1-p_j) \le v_j(1-p_i)`$ | `foundationSpec` (`Master.lean` / `Core.lean` / `PoSep.lean`) |
| **Main Theorem 1 (Adaptivity Collapse vs. Separation & $`\mathrm{PoSep} = k`$)** | **(1a)** At $`B = \infty`$, every valid adaptive tree collapses with identical expected pay to $`\mathrm{LP}_{\mathrm{MinPay}}(\mathcal{F})`$ and non-adaptive AoN; **(1b)** exact $`\mathrm{PoSep}_{\mathrm{MinPay}}(m, k) = \mathrm{PoSep}_{\mathrm{MinBudget}}(m, k) = k`$ (universal $`\le k`$ & asymptotic $`> k - \varepsilon`$) and identical closed form $`\frac{mc}{1-\rho^k}`$; **(1c)** under finite $`B`$, explicit $`m = 3, k = 2`$ family $`I(\delta)`$ yields $`B_{\mathrm{ad}} \le \frac{3}{3-4\delta}`$ vs 3-line Farkas dual $`B_{\mathrm{na}} \ge \frac{3}{2(1+\delta)}`$ (ratio $`\to 3/2`$, universal $`\le k`$), and fail-fast AoN cuts audit cost from $`kv`$ to $`v \sum_{r<k} p^r`$ | `mainTheorem1Spec` (`Master.lean` / `Core.lean` / `PoSep.lean` / `AdaptGap.lean`) |
| **Main Theorem 2 (Uncertainty Principle, Russo–Abel Barrier & 3-Regime Phase Transition)** | **(2a)** Universal $`B \cdot D_K \ge \sum \frac{v_i c_i}{p_i - q_i}`$, exact 1-task spot-audit tightness, and finite transfer-cap $`B`$ equilibrium attainment over `DetBinTree`; **(2b)** Stirling-free $`b^*(n, p) \le \frac{2}{\sqrt{np(1-p)+1}}`$ and Russo–Abel/TV `Min-Budget` barrier (without assuming monotone $`t`$) + exact-k AoN barrier $`\frac{mc}{p^k - q^k}`$; **(2c)** for $`p+q \ge 1, \lambda = v/B`$, exact 3-regime anti-bundling diagram: Regime I ($`\lambda \ge \frac{pq}{1-q}`$) $`k=1`$ beats all adaptive trees via Bellman $`(J, I)`$, Regime II ($`\frac{pq}{2-p-q} \le \lambda < \frac{pq}{1-q}`$) $`k=1`$ beats all non-adaptive via $`\Psi_{k,s}`$ while adaptive fail-fast $`k=2`$ wins, Regime III ($`\lambda < \frac{pq}{2-p-q}`$) non-adaptive $`k=2`$ AoN wins; unconditional $`\lambda \ge \frac{pq}{p-q}`$; $`m`$-independent AoN cap $`K_0`$; low-reliability reversal at $`(1/2, 1/4)`$ ($`80/11 < 22/3`$, $`696/85 < 42/5`$) | `mainTheorem2Spec` (`Master.lean` / `Core.lean` / `Russo.lean` / `PhaseBase.lean` / `PhaseMain.lean`) |
| **Main Theorem 3 ($`\mathrm{TP}_2`$, Thresholds & 2-Constraint IC)** | **(3a)** Division-free Hypergeometric-Binomial `TP_2` (`PF_2` + Cauchy–Binet) and randomized $`k`$-audit threshold $`(s, \alpha)`$ optimality for `Min-Budget` & `Budgeted Min-Pay` (incl. $`p=1`$); **(3b)** guarded exact $`\Delta^2_\ell F^{(m,k)}_s`$ identity and 3-term `TP_2` 2-constraint IC reduction ($`\ell = 0`$ & $`\ell = m-1`$) for all $`1 \le k \le m`$ | `mainTheorem3Spec` (`Master.lean` / `TP2.lean` / `TwoConstraint.lean`) |
| **Main Theorem 4 (Complexity Dichotomy)** | **(4a)** `icSlack` submodularity for all downward-closed $`\mathcal{F}`$, exact $`k = 2`$ $`s\text{--}t`$ Min-Cut identity with $`e_{ij} \ge 0`$, $`k = 1`$ closed form, and explicit $`m = 5, k = 2`$ prefix+suffix failure ($`\frac{154}{15} < \frac{34}{3}`$); **(4b)** exact `HasPartition ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)` NP-hardness equivalence under heterogeneous integer costs $`\sum_{i \in A} v_i \le V`$ | `mainTheorem4Spec` (`Master.lean` / `Complexity.lean`) |
| **Non-Vacuity (`NV1`–`NV5`)** | Concrete rational/integer witnesses across all four main theorems ($`\delta = 1/100`$, $`(1/2, 1/4)`$ reversal, $`m = 4, k = 2`$ strict `TP_2` minor $`273/4000`$, $`m = 5, k = 2`$ non-prefix gap, and `Partition` YES `[1,2,3]` / NO `[2,4,8]`) | `nonVacuitySpec` (`Master.lean` / `NonVacuity.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5:

- **Bounded AoN batch size (`m1`):** Lean proves the $`m`$-independent threshold $`\exists K_0(P, \lambda)`$ (explicit witness $`\max(1, \lfloor \frac{p+\lambda}{\lambda(p-q)} \rfloor + 1)`$) on the exact-k AoN cost formula; the tighter $`O_{p,q}(\log(1/\lambda))`$ scaling as $`\lambda \to 0^+`$ and contract-level lower-bound link via `(1b)+(2b)` are stated as an elementary prose corollary.
- **Boundary guards (`m2`) & spot-audit domain (`n1`):** The finite-k algebraic Russo–Abel/TV inequality itself also holds at $`p = 1`$ (`P.p < 1` in `Statement.lean:578` reflects asymptotic $`b^*(k-1, p) = O(1/\sqrt{k})`$ scaling); `C.Valid` in `(3b-ii)` is unused in `two_constraint_reduction_3b` (`_hCvalid` at `TwoConstraint.lean:623`) because $`C.\mu(A) = 0`$ for $`\lvert A \rvert < k`$ (and `IsThresholdContract` + $`0 \le B`$ guarantees nonnegativity on all support sets $`\lvert A \rvert = k`$, so setting $`t = 0`$ off-support yields `C.Valid`); and $`B \ge \frac{mc}{p-q}`$ in `(2c)` is the exact necessary and sufficient feasibility threshold for $`k = 1`$ comparison (`FoundationSpec (F4)`), while the Regime I Bellman lower bound holds for all $`B > 0`$.
- **Algorithmic complexity, A2 CoMI context & Borel extension (`m3`, `n2`):** Fixed-k Ellipsoid + SFM `XP` runtime (`4a`), Turing-machine polynomial-time computability of the $`O(\log H)`$-bit reduction (`4b`), contextual comparison with A2 Theorem 5.1 CoMI non-existence (`2a`), and Carathéodory extension from finite-branching `AuditTree` (`WType`) to arbitrary Borel probability measures over finite-depth policies are stated transparently in prose over the kernel-proved algebraic, compactness, and decision-equivalence theorems.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_audited_multitask.py`](verify/verify_audited_multitask.py) (`verify/test_verify.py`, `7` pytest tests, `< 1s`) uses **100% Python 3.10+ standard library only** (`fractions.Fraction` and arbitrary-precision integers, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis exploration (not shipped as proof evidence), numerical linear programming (SciPy/NumPy) and symbolic algebra (SymPy) were used solely as heuristic candidate search to discover Farkas duals and Bernstein polynomial decompositions prior to exact rational verification. Every check in `verify/verify_audited_multitask.py` is 100% pure-stdlib exact arithmetic, and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following four questions remain **open** and are not claimed:

1. **Complexity of uniform-capacity $`\lvert A \rvert \le k`$ heterogeneous `Min-Pay` when $`k = \Theta(m)`$ is part of the input** (`P` vs `NP`-hard beyond fixed-k `XP` solvability via submodular minimization).
2. **Exact worst-case `Min-Budget` adaptivity gap $`\sup B_{\mathrm{na}} / B_{\mathrm{ad}}`$ for $`k \ge 3`$** (proved in $`[3/2, 2]`$ at $`k = 2`$ and $`\le k`$ generally).
3. **Closed-form expression for the low-reliability ($`p + q < 1`$) adaptive anti-bundling threshold $`\lambda^*_{\mathrm{adapt}}(p, q)`$** (Wald SPRT-type tree limit vs our unconditional bound $`\frac{pq}{p-q}`$ and $`(1/2, 1/4)`$ witness $`5/22 > 1/6`$).
4. **Correlated / MMLRP task outcomes beyond independence under verification bottlenecks $`k < m`$**.

---

## 5. Repository Layout

```text
audited-multitask-contracts/
├── AuditedMultitask.lean             # Thin 0-declaration root barrel (22 lines)
├── AuditedMultitask/
│   ├── Statement.lean                # Proof-free Mathlib-only spec (789L, 0 user thms)
│   ├── Core.lean                     # Leaf LR, Thm 1a, Uncertainty & DetBinTree compactness (1,588L)
│   ├── PoSep.lean                    # Separable F4, A3 F3, PoSep=k, fail-fast & Mitten F5 (1,351L)
│   ├── AdaptGap.lean                 # Thm 1c I(delta) adaptivity gap -> 3/2 & NV1 (445L)
│   ├── Russo.lean                    # Stirling-free peak, unimodality & Russo-Abel/TV Thm 2b (1,316L)
│   ├── PhaseBase.lean                # Potential Psi_{k,s}, 10 barycentric certs & induction (835L)
│   ├── PhaseMain.lean                # Bellman (J,I), 3-regime phase diagram & reversals Thm 2c (1,521L)
│   ├── TP2.lean                      # Cauchy-Binet PF_2/TP_2 & threshold optimality Thm 3a (1,886L)
│   ├── TwoConstraint.lean            # Guarded Delta^2 & 2-constraint IC reduction Thm 3b (700L)
│   ├── Complexity.lean               # Submodularity, k=2 Min-Cut, m=5 witness & Partition Thm 4 (1,170L)
│   ├── NonVacuity.lean               # Concrete witnesses NV1-NV5 & supplementary checks (281L)
│   └── Master.lean                   # All 6 headline specs & master theorem (135L)
├── scripts/
│   ├── check_axioms.lean             # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean     # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_audited_multitask.py   # Pure-stdlib exact Fraction verifier (max_abs_error = 0)
│   ├── test_verify.py                # 7 pytest verification checks (< 1s)
│   └── requirements.txt              # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                      # Self-contained full-proof standalone manuscript
│   └── Main.pdf                      # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml      # Serial build, check_axioms, spec_checks, leanchecker, pytest
├── formalization.yaml                # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                   # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff                      # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                           # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `AuditedMultitask/Statement.lean` against the canonical anchors (`arXiv:2109.14260v2`, `arXiv:2603.17212v2`, `arXiv:2612.06008v1`), prior-art attribution, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks.

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
