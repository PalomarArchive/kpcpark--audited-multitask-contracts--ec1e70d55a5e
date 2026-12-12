# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying standalone original manuscript (`paper/Main.tex`) — conservatively extending
three canonical anchors:

> - **A1:** P. Dütting, T. Ezra, M. Feldman, and T. Kesselheim, *Combinatorial Contracts*, FOCS 2021 / *SIAM J. Comput.* ([`arXiv:2109.14260v2`](https://arxiv.org/abs/2109.14260), DOI `10.1109/FOCS52979.2021.00084`; baseline Dütting–Roughgarden–Talgam-Cohen, ACM EC 2019, DOI `10.1145/3328526.3329591`).
> - **A2:** E. Saig, T. Garbuz, A. D. Procaccia, I. Talgam-Cohen, and J. Tucker-Foltz, *Adaptive Contracts for Cost-Effective AI Delegation*, ICML 2026 ([`arXiv:2603.17212v2`](https://arxiv.org/abs/2603.17212), DOI `10.48550/arXiv.2603.17212`).
> - **A3:** E. Saig, I. Talgam-Cohen, and Y. Tolkowsky, *Multitask Contracts: Realizing the Value of Bundling*, Dec 2026 ([`arXiv:2612.06008v1`](https://arxiv.org/abs/2612.06008), DOI `10.48550/arXiv.2612.06008`).

one-to-one onto the **single proof-free Lean 4.36.0 specification file**
[`AuditedMultitask/Statement.lean`](AuditedMultitask/Statement.lean) (`795` lines, `45,679` bytes, `sha256: 4aa013c7a4798527...`, `9` explicit `Mathlib.*` imports on lines `3–11`, `0` local imports, `0` user theorems/proofs). On this `palomar` branch, the `11` selected core headline theorems are additionally isolated in the concise Mathlib-only [`Challenge.lean`](Challenge.lean) (`277` lines, `19,336` bytes, `sha256: 1ec4eeddc2425da3...`, `9` explicit `Mathlib.*` imports on lines `3–11`) paired with [`Solution.lean`](Solution.lean) and [`comparator.json`](comparator.json) for Palomar Registry verification (`main` / `v1.0.0` remains untouched; classical baselines in `FoundationSpec` and companion results remain in `AuditedMultitask/` outside `comparator.json`).

A human referee does **not** need to read the `11,294` lines of downstream proofs across the other 11 modules to trust logical validity: once the definitions and `: Prop` statements in `AuditedMultitask/Statement.lean` (or the `11` selected declarations in `Challenge.lean`) are accepted as faithful to the AMC-VB model and anchors A1/A2/A3, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem across all 12 declaration modules from the standard axioms `{propext, Classical.choice, Quot.sound}` alone, while Palomar Comparator (`con-ron` and `NanoDa` replays via `.github/workflows/palomar-preflight.yml` and Palomar Registry) independently verifies the `11` declarations selected in `comparator.json`.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 12 acyclic declaration modules and thin root barrel AuditedMultitask.lean
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (43 computable defs),
#    Tier 2 (75 principal theorems across 11 proof modules), Tier 3 (13-file source guard)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 12 declaration modules; thin barrel excluded)
for mod in Statement Core PoSep AdaptGap Russo PhaseBase PhaseMain TP2 \
           TwoConstraint Complexity NonVacuity Master; do
  lake env leanchecker -v "AuditedMultitask.$mod"
done

# 6. Pure-stdlib exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`I = (c_i, p_i, q_i)_{i=1}^m`$ | `MultitaskInstance m`, `.Valid` (`L72–L79`) | Independent binary-effort, binary-outcome tasks: $`c_i > 0, 0 \le q_i < p_i \le 1`$; $`\rho_i = q_i / p_i \in [0, 1)`$ |
| $`\mathcal{F}, \mathcal{F}_k, \mathcal{F}_V`$ | `IsDownwardClosed`, `uniformAuditFamily`, `budgetAuditFamily` (`L123–L133`) | Nonempty downward-closed audit family; uniform $`\lvert A \rvert \le k`$; budget $`\sum_{i \in A} v_i \le V`$ |
| $`(\mathcal{T}, t), D_K(\mathcal{T})`$ | `AuditTree m`, `.Valid`, `.expectedPay`, `.expectedAuditCost` (`L148–L228`) | Finite-branching randomized adaptive tree (`WType`) enforcing $`i \notin \mathrm{visited}`$ & $`\mathrm{insert}\,i\,\mathrm{visited} \in \mathcal{F}`$ |
| $`(\mu, t), B`$ | `NonAdaptiveContract m`, `.BoundedBy`, `.IsAoN` (`L231–L271`) | Non-adaptive mixture $`\mu \in \Delta(\mathcal{F})`$ with limited liability $`0 \le t(A, Y) \le B`$ |
| $`(\mu, t_i), \mathrm{SepOpt}`$ | `SeparableAuditContract m`, `sepMinPayOpt`, `sepMinBudgetOpt` (`L275–L313`) | General separable contract $`\sum_{i \in A} t_i(A, Y_i)`$; benchmarks $`\sum \frac{c_i}{1-\rho_i}`$ and $`\sum \frac{c_i}{p_i-q_i}`$ |
| $`\mathrm{LP}_{\mathrm{MinPay}}(\mathcal{F})`$ | `MinPayLPFeasible` (`L317–L323`) | Nonnegative weights $`w_A \ge 0`$ on $`\mathcal{F}`$: $`\sum_A w_A (1 - \prod_{i \in A \setminus S} \rho_i) \ge c(K) - c(S)`$ |
| $`b_{n,p}(j), b^*(n, p), \mathrm{TV}_k`$ | `binomPMF`, `binomPeak`, `binomTV` (`L327–L342`) | Binomial PMF, mode peak $`\max_{0 \le j \le n} b_{n,p}(j)`$, total variation $`\mathrm{TV}(\mathrm{Bin}(k,p),\mathrm{Bin}(k,q))`$ |
| $`P^{(m,k)}_\ell(s), F^{(m,k)}_s(\ell)`$ | `hyperBinomPMF`, `hyperBinomTail`, `IsThresholdContract` (`L349–L366`) | Hypergeometric-Binomial success-count PMF/tail and randomized $`k`$-audit threshold contract $`(s, \alpha)`$ |
| $`g_w(T), \mathrm{Cap}, \mathrm{Part}`$ | `icSlack`, `minCutVertexWeight`, `minCutEdgeWeight`, `stCutCap`, `HasPartition` (`L373–L398`) | IC slack $`g_w(T)`$, exact $`k=2`$ $`s`$-$t$ cut capacity, and exact `Partition` decision predicate |

---

## 3. Three-Column Boundary Sheet (Anchors A1/A2/A3 & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Anchor Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| Base multitask instance (A1/A3 §2) | `MultitaskInstance`, `Valid`, `IdenticalParams`, `rho`, `obsProb` (`Statement.lean:72–121`) | $`c_i > 0, 0 \le q_i < p_i \le 1`$; division-free `obsProb S A Y`; $`\rho_i = q_i / p_i \in [0, 1)`$ (never $`0/0`$) |
| Audit families (A2 §2, §7 / A3 §2) | `IsDownwardClosed`, `uniformAuditFamily`, `budgetAuditFamily` (`Statement.lean:123–133`) | Nonempty ($`\emptyset \in \mathcal{F}`$) and downward-closed; $`\mathcal{F}_m = 2^K`$ recovers A3 verbatim |
| Randomized adaptive tree (A2 §2, §5) | `AuditOp`, `AuditTree`, `ValidAt`, `Valid`, `NonnegPay`, `BoundedPay`, `TreeImplementsFullEffort` (`Statement.lean:135–228`) | Finite-branching `WType`; statically forbids re-querying $`i \in \mathrm{visited}`$ and enforces $`\mathrm{insert}\,i\,\mathrm{visited} \in \mathcal{F}`$; $`0 \le t(\ell) \le B`$ |
| Non-adaptive & general separable contracts (A3 §2) | `NonAdaptiveContract`, `SeparableAuditContract`, `sepMinPayOpt`, `sepMinBudgetOpt`, `MinPayLPFeasible` (`Statement.lean:231–323`) | General separable allows arbitrary $`\mu \in \Delta(\mathcal{F})`$ and per-task limited-liability $`t_i(A, Y_i) \ge 0`$ |
| **Foundation (`F1`–`F5`)** (A3 $`k=m`$, Laux 2001, Mitten 1960 / Simon–Kadane 1975) | `FoundationSpec` (`Statement.lean:431–474`; `Master.lean:51`) | `(F1)` `obsProb` $`\ge 0`$, sum $`1`$; `(F2)` non-adaptive embedding into `AuditTree`; `(F3)` $`k=m`$ exact A3 & Laux $`\frac{mc}{1-\rho^m}`$; `(F4)` general separable optima $`\sum \frac{c_i}{1-\rho_i}`$ and $`\sum \frac{c_i}{p_i-q_i}`$; `(F5)` adjacent swap $`v_i(1-p_j) \le v_j(1-p_i)`$ |
| **Main Thm 1(a)** (`Min-Pay` collapse) | `MainTheorem1Spec` (`Statement.lean:487–494`; `Core.lean:800`) | $`\forall I.\mathrm{Valid}, \mathrm{IsDownwardClosed}\,\mathcal{F}`$: every valid $`T \ge 0`$ implementing $`K`$ maps via division-free leaf LR to `MinPayLPFeasible w` with $`\sum w_A = \mathbb{E}_K[t]`$, and every `w` lifts to an AoN non-adaptive contract |
| **Main Thm 1(b)** ($`\mathrm{PoSep} = k`$) | `MainTheorem1Spec` (`Statement.lean:496–520`; `PoSep.lean:703,796,855,916`) | $`\forall 1 \le k \le m`$: identical `Min-Pay` $`= \frac{mc}{1-\rho^k}`$; universal $`\mathrm{SepOpt} \le k \cdot \mathrm{OPT}_{\mathrm{Adapt}}`$ & $`\forall \varepsilon > 0, \exists I, (k-\varepsilon)\mathrm{OPT} < \mathrm{SepOpt}`$ for both `Min-Pay` and `Min-Budget` |
| **Main Thm 1(c)** (Finite-$`B`$ gap & fail-fast) | `MainTheorem1Spec` (`Statement.lean:522–543`; `AdaptGap.lean:412`; `PoSep.lean:1089,1187`) | $`\forall \delta \in (0, 1/8)`$ on $`I(\delta)`$: $`B_{\mathrm{ad}} \le \frac{3}{3-4\delta}`$ vs $`B_{\mathrm{na}} \ge \frac{3}{2(1+\delta)}`$ (quotient of these displayed cap bounds $`\to 3/2`$ as $`\delta \to 0^+`$, giving a lower bound on the limiting gap; universal upper bound $`\le k`$; division-free fail-fast AoN cost $`v \sum_{r<k} p^r`$) |
| **Main Thm 2(a)** (Uncertainty & attainment) | `MainTheorem2Spec` (`Statement.lean:556–577`; `Core.lean:986,1012,1432`) | For every valid, $`B`$-bounded, **full-effort-IC** adaptive tree, $`B \cdot D_K \ge \sum \frac{v_i c_i}{p_i-q_i}`$; equality via 1-task spot-audit for $`B \ge \mathrm{sepMinBudgetOpt}(I)`$; minimum full-effort total cost `totalTreeCost` attained by $`T^*`$ among valid $`B`$-bounded full-effort-IC `AuditTree`s via finite-topology `DetBinTree` polytope (equilibrium interpretation restricted to full-effort implementation under standard indifference tie-breaking) |
| **Main Thm 2(b)** (Peak & Russo–Abel/TV) | `MainTheorem2Spec` (`Statement.lean:579–594`; `Russo.lean:634,1045,1269`) | $`b^*(n, p) \le \frac{2}{\sqrt{np(1-p)+1}}`$; for $`P.p < 1`$ (see `m2` in §5), every (possibly non-monotone) non-adaptive $`k`$-audit contract satisfies $`B \ge \max(\frac{mc}{k(p-q)b^*(k-1,p)}, \frac{mc}{\mathrm{TV}_k})`$; exact-$`k`$ AoN requires $`B \ge \frac{mc}{p^k-q^k}`$ |
| **Main Thm 2(c)** (3-regime phase & reversal) | `MainTheorem2Spec` (`Statement.lean:596–634`; `PhaseMain.lean:1449`) | Identical tasks with $`p < 1, v > 0, B > 0, p+q \ge 1`$, $`\lambda = v/B`$: lower bounds $`mc(p+v/B)/(p-q) \le \mathrm{totalCost}`$ hold for all $`B > 0`$ over all valid $`B`$-bounded full-effort-IC adaptive trees in Regime I ($`\lambda \ge \frac{pq}{1-q}`$ or unconditional $`\lambda \ge \frac{pq}{p-q}`$) and non-adaptive contracts in Regime II ($`0 < q, \lambda \ge \frac{pq}{2-p-q}`$), implying $`k=1`$ optimality whenever $`B \ge \frac{mc}{p-q}`$; for $`m \ge 2, 0 < q < p < 1, B \ge \frac{mc}{p-q}`$, strict $`k=2`$ adaptive witness in Regime II (constructed as fail-fast in proof) and strict $`k=2`$ AoN witness in Regime III beat $`k=1`$; $`\exists K_0(P,\lambda)`$ AoN cap (`m1`); low-reliability reversal at $`(1/2, 1/4), B=12`$ |
| **Main Thm 3(a–b)** ($`\mathrm{TP}_2`$, thresholds & 2-constraint IC) | `MainTheorem3Spec` (`Statement.lean:641–679`; `TP2.lean:540,1482`; `TwoConstraint.lean:260,277,625`) | Division-free `hyperBinomPMF_tp2` ($`0 \le q \le p \le 1`$); randomized threshold $`(s, \alpha)`$ optimality for $`1 \le k \le m`$ (incl. $`p=1`$); guarded $`\Delta^2_\ell F^{(m,k)}_s`$ ($`k=1`$ zero, $`k \ge 2`$ exact formula); 2-constraint IC equivalence $`\ell = 0 \land \ell = m-1`$ |
| **Main Thm 4(a–b)** (Submodular/Min-Cut vs `Partition`) | `MainTheorem4Spec` (`Statement.lean:687–731`; `Complexity.lean:80,238,514,659,968`) | `icSlack` submodular; $`k=2`$ $`\mathrm{stCutCap} = \mathrm{icSlack} + \sum \max(-d_i, 0)`$ with $`e_{ij} \ge 0`$; $`k=1`$ closed form; $`m=5, k=2`$ prefix+suffix failure $`\frac{154}{15} < \frac{34}{3}`$; $`\forall H \ge 2`$, `HasPartition a H ↔ OPT ≤ 16 H^2 / (8 H^2 - 1)` |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:739–778`; `NonVacuity.lean:282`) | Concrete witnesses: $`\delta=1/100`$ ($`75/74, 150/101, 148/101`$), low-rel ($`80/11, 696/85`$), $`m=4, k=2`$ strict `TP_2` ($`273/4000`$), $`m=5, k=2`$ ($`154/15 < 34/3`$), `Partition` YES `[1,2,3]` / NO `[2,4,8]` |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `AuditedMultitask/Master.lean` (`nonVacuitySpec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (run in `verify.yml` CI on `main`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Invalid instances, families, trees, and transfers rejected (`scripts/specification_checks.lean` §1):** Zero effort cost (`invalid_zero_effort_cost`), degenerate $`q = p`$ (`invalid_q_eq_p`), empty family $`\emptyset`$ (`invalid_empty_audit_family`), non-downward-closed family `{{0}}` omitting $`\emptyset`$ (`invalid_non_downward_closed`), repeated query of task `0` along one path (`invalid_repeated_task_query`), depth-2 tree violating $`k=1`$ (`invalid_exceeds_capacity_k1`), negative leaf payment `-1` (`invalid_negative_transfer`), and leaf payment `5 > B = 4` (`invalid_cap_exceeded`) are all formally refuted.
- **Exact family & worked-example checks (`scripts/specification_checks.lean` §2–§3):** `(uniformAuditFamily 3 2).card = 7`, `uniformAuditFamily 3 3 = Finset.univ`, `budgetAuditFamily partYes3 3` admits `{0,1}` and `{2}` while excluding `{0,1,2}`, and the worked example $`m=2, c=1, p=3/4, q=1/2, B=8`$ verifies $`\lambda_{\mathrm{na}}=1/2, \lambda_{\mathrm{ad}}=3/4`$, Regime II ($`\lambda=5/8`$: $`\mathrm{FF}_2 = 53/5 < k_1 = 11 < \mathrm{AoN}_2 = 58/5`$), and Regime III ($`\lambda=1/4`$: $`\mathrm{AoN}_2 = 34/5 < k_1 = 8`$).

### 4.2 Dual-Definition & Derived Equivalences
- Exact $`k = m`$ collapse: `uniformAuditFamily m m = Finset.univ` (`PoSep.lean:436`), reproducing A3 verbatim (`FoundationSpec (F3)`).
- Exact $`k = 2`$ cut-to-slack identity: `stCutCap I w T = icSlack I (uniformAuditFamily m 2) w T + ∑ i, max (-minCutVertexWeight I w i) 0` for every $`T \subseteq \mathrm{Fin}\,m`$ (`Complexity.lean:238`).
- Exact 2-constraint IC iff characterization: `C.ImplementsFullEffort ↔ (full shirk) ∧ (∃ i, single shirk)` (`TwoConstraint.lean:625`).
- Exact `Partition` decision equivalence: `HasPartition a H ↔ ∃ T, ... ∧ E_K[t] ≤ 16 H^2 / (8 H^2 - 1)` (`Complexity.lean:968`).

### 4.3 Canonical-Anchor Baseline Reproductions (`FoundationSpec`)
- **A1/A3 observation & embedding (`F1`–`F2`):** Nonnegativity and unit normalization of `obsProb S A Y`, and exact embedding of every valid non-adaptive contract into `AuditTree` preserving every effort-subset expected pay, audit cost, and transfer bound.
- **A3 full-observation & Laux (2001) formula (`F3`):** At $`k = m`$, exact `Min-Pay` optimum $`\frac{mc}{1-\rho^m}`$ over all adaptive trees, attained by non-adaptive AoN.
- **General separable optima (`F4`) & Mitten (1960) / Simon–Kadane (1975) (`F5`):** Exact optima $`\sum \frac{c_i}{1-\rho_i}`$ and $`\sum \frac{c_i}{p_i-q_i}`$ over arbitrary $`\mu \in \Delta(\mathcal{F}_k)`$, and adjacent-swap optimality $`v_i(1-p_j) \le v_j(1-p_i)`$ for sequential fail-fast screening.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `i ∉ visited` in `AuditTree.ValidAt` | Querying the same binary task repeatedly along a path would fabricate independent repeated samples, breaking `uncertainty_principle` and `mainTheorem1a` |
| Drop `0 ≤ t` (`NonnegPay`) | Unbounded negative penalties eliminate limited liability and break `Min-Pay` collapse and `PoSep = k` |
| Drop `B < ∞` (`BoundedPay B`) | Setting $`B \to \infty`$ collapses adaptivity (`mainTheorem1a`) and lets verification cost vanish (`A2 Thm. 5.1` non-existence) |
| Drop `1 ≤ p + q` in Main Thm 2(c) | At $`(p, q) = (1/2, 1/4)`$ ($`p+q = 3/4 < 1`$), non-adaptive 2-of-3 ($`80/11 < 22/3`$) and depth-3 adaptive $`T^*`$ ($`696/85 < 42/5`$, $`\lambda_{\mathrm{crit}} = 5/22 > 1/6`$) beat $`k = 1`$ above the high-reliability boundaries (`NV2`) |
| Drop `B ≥ mc / (p - q)` in Main Thm 2(c) | By `FoundationSpec (F4)`, 1-task separable spot-auditing is infeasible for $`B < \frac{mc}{p-q}`$, so the $`k=1`$ benchmark cannot be attained (`n1`) |
| Drop `2 ≤ k` in `hyperBinomTail_second_diff` | At $`k = 1`$, $`F^{(m,1)}_1(\ell)`$ is strictly linear in $`\ell`$ so $`\Delta^2_\ell \equiv 0`$, handled by the separate `k = 1` conjunct |
| Drop `2 ≤ H` in Main Thm 4(b) (`H = 1`) | With $`a_i \ge 1, \sum a_i = 2`$, $`a = (1, 1)`$ is always YES; $`H \ge 2`$ ensures strict gap $`\frac{16H^2}{8H^2-1} < \frac{2H}{H-1}`$ |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Indexing:** Tasks are `0`-indexed via `Fin m`; effort subsets $`S`$ and audit subsets $`A`$ are `Finset (Fin m)` with full effort $`K = \mathrm{Finset.univ}`$.
2. **Division-free boundary handling (`q_i = 0`, `p_i = 1`):** `obsProb`, `expectedPay_ge_leafWeight_lr`, `hyperBinomPMF_tp2`, `failFast_aon_savings`, and `threshold_optimality_3a` avoid dividing by $`1 - p_i`$ or $`q_i`$, remaining valid at $`q_i = 0`$ and $`p_i = 1`$.
3. **Static path distinctness:** `AuditTree.ValidAt F visited` enforces `i ∉ visited` and `insert i visited ∈ F` statically along every branch, guaranteeing bounded tree depth $`\le m`$ and exact correspondence with finite-support mixtures over `DetBinTree m m`.
4. **Noncomputable `ℝ` definitions vs. computable builders:** Real-valued quotients/sums (`rho`, `sepMinPayOpt`, `binomTV`, `hyperBinomPMF`, `icSlack`, `stCutCap`, `phasePotential`, `bellmanJ`/`bellmanI`) use `noncomputable def`, whereas 43 model/tree/combinatorial definitions (37 Tier 1a, 6 strictly choice-free Tier 1b) are computable and audited in `scripts/check_axioms.lean`.
5. **Corner case `k = 0` or `m = 0`:** All theorem specs explicitly guard $`1 \le k \le m`$ (or $`2 \le m`$ in Main Thm 2(c), $`2 \le H`$ in Main Thm 4(b)); empty audit family is excluded by `IsDownwardClosed.1 : F.Nonempty`.

---

## 5. Strict Lean-vs-Prose & Transparency Boundaries (`m1`–`m3`, `n1`–`n2`)

We explicitly preserve every boundary between machine-checked Lean 4.36.0 kernel theorems and prose corollaries or contextual discussions in `paper/Main.tex`:

| Topic (Audit Tag) | Checked in Lean 4.36.0 Kernel | Scope / Prose Boundary (`Main.tex`) |
| :--- | :--- | :--- |
| **Bounded AoN batch size (`m1`)** | `aon_bounded_batch_size` (`PhaseMain.lean:1131`) proves $`\forall P, \lambda > 0, \exists K_0(P, \lambda)`$ (explicit witness $`\max(1, \lfloor \frac{p+\lambda}{\lambda(p-q)} \rfloor + 1)`$) such that $`\forall m \ge k \ge K_0`$, $`k=1`$ strictly beats the AoN cost formula $`\frac{mc(p^k + \lambda k)}{p^k - q^k}`$ | The tighter $`O_{p,q}(\log(1/\lambda))`$ asymptotic scaling as $`\lambda \to 0^+`$ and contract-level AoN lower-bound link via `(1b)+(2b)` are stated transparently as an elementary prose corollary |
| **`P.p < 1` guard in `(2b)` & `C.Valid` in `(3b-ii)` (`m2`)** | `russo_abel_minBudget_barrier` (`Statement.lean:582`) includes `P.p < 1`; `two_constraint_reduction_3b` (`Statement.lean:673`) includes `C.Valid (uniformAuditFamily m k)` | The finite-k algebraic Russo–Abel/TV inequality itself also holds at $`p = 1`$ (the `P.p < 1` guard reflects asymptotic $`b^*(k-1, p) = O(1/\sqrt{k})`$ scaling); `C.Valid` in `(3b-ii)` is unused in `two_constraint_reduction_3b` (`_hCvalid` at `TwoConstraint.lean:627`) because $`C.\mu(A) = 0`$ for $`\lvert A \rvert < k`$ (and `IsThresholdContract` + $`0 \le B`$ ensures $`t \ge 0`$ on all support sets $`\lvert A \rvert = k`$, so setting $`t = 0`$ off-support yields `C.Valid`) |
| **Algorithmic complexity & A2 CoMI context (`m3`)** | Lean proves `icSlack_submodular`, exact $`k=2`$ `stCutCap_eq_icSlack`, `minPayLP_k1_closed_form`, $`m=5, k=2`$ witness (`4a`), exact `HasPartition ↔ OPT ≤ 16 H^2 / (8 H^2 - 1)` (`4b`), and `finite_budget_equilibrium_attainment` (`2a`) | **(i)** Fixed-$`k`$ `XP` runtime via Ellipsoid + SFM (`4a`), **(ii)** Turing-machine poly-time computability of the $`O(\log H)`$-bit encoding $`4H^3, 8H^2-1`$ (`4b`), and **(iii)** contextual comparison with `A2 Thm. 5.1` CoMI non-existence and $`B=\infty, v>0`$ vanishing-audit infimum are prose consequences over the kernel-proved algebraic/compactness/decision theorems |
| **Spot-audit domain $`B \ge \frac{mc}{p-q}`$ (`n1`)** | `MainTheorem2Spec (2c)` assumes $`B \ge \frac{mc}{p-q}`$ | By `FoundationSpec (F4)`, $`B \ge \frac{mc}{p-q}`$ is the exact necessary and sufficient feasibility threshold for $`k=1`$ comparison; under $`p+q \ge 1`$, $`p^2 - q^2 \ge p - q`$ automatically makes $`k=2`$ feasible; the Regime I Bellman lower bound `adaptive_k1_optimal_of_bellman` holds for all $`B > 0`$ |
| **Finite-branching `AuditTree` vs. general Borel measures (`n2`)** | `AuditTree m` (`WType`) covers all finite-branching randomized adaptive trees with bounded depth $`\le m`$ | Because the underlying deterministic topologies `DetBinTree m m` form a finite set, Carathéodory's theorem and leafwise expectation extend all lower bounds and attainment from `AuditTree` to arbitrary Borel probability measures over finite-depth adaptive policies without loss (noted explicitly in `Main.tex`) |
| **Preliminary exploratory solvers** | **Not used** as proof evidence | Preliminary hypothesis search used numerical LP (SciPy/NumPy) and SymPy solely to discover candidate Farkas duals and Bernstein decompositions prior to exact rational verification; `verify/verify_audited_multitask.py` uses 100% Python stdlib exact `Fraction`/`int` arithmetic (`max_abs_error = 0`) |

---

## 6. Axiom, Isolation & Compiler-Override Guard (`scripts/check_axioms.lean`)

- **Tier 0 (`AuditedMultitask.Statement` `.olean` isolation):** Loads `AuditedMultitask.Statement` independently via `Lean.importModules` (`trustLevel := 0, loadExts := false`), confirming:
  - `11` direct header imports (`9` explicit `Mathlib.*` lines `L3–L11` plus Lean 4's `2` implicit `Init` imports), **every one** starting with `Init`, `Std`, or `Mathlib`;
  - `3,791` transitive external/toolchain modules and **0** other `AuditedMultitask.*` modules;
  - **`0` non-internal user theorems**, `27` Lean 4 compiler-auxiliary internal theorems (filtered by `isCompilerAuxName`), `0` custom axioms, `131` non-internal declarations, `203` total declarations.
- **Tier 1a (`37` computable `def`s, standard `{propext, Classical.choice, Quot.sound}`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe`, covering `IdenticalParams.toMultitask`, `effortCost`, `shirkCost`, `succProb`, `obsProb`, `uniformAuditFamily`, `budgetAuditFamily`, `AuditArity`, `AuditTree.{leaf,query,chance,expectedPay,expectedAuditCost,auditProb}`, `totalTreeCost`, `NonAdaptiveContract.{expectedPay,expectedAuditCost}`, `totalNonAdaptCost`, `SeparableAuditContract.{totalTransfer,expectedPay}`, `binomPMF`, `maxOnRange`, `binomPeak`, `binomConvPMF`, `failFastSeqCost`, `listToAuditTree`, `leafWeight`, `DetBinTree.toAuditTree`, `instFintypeDetBinTree`, `failFastListTree`, `adaptGapTree`, `binomTail`, `lowRelBranch`, `seqConv`, `shiftKernel`, `bernPMF`, and `convTail`.
- **Tier 1b (`6` choice-free computable `def`s, strictly `{propext, Quot.sound}` — zero `Classical.choice`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` with zero `Classical.choice`, covering `detBinTreeZeroEquiv`, `detBinTreeSuccEquiv` (`[propext]`), `partYes3`, `partNo3`, `partYes4`, and `partNo4` (`5` with empty axiom list `[]`). Together Tiers 1a + 1b audit `43` computable definitions.
- **Tier 2 (`75` principal theorems across all 11 proof modules):** Strictly inside `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`, covering all `7` headline specification theorems in `AuditedMultitask/Master.lean` plus `68` principal theorems across `Core` through `NonVacuity`.
- **Tier 3 (13-file compiler-override & `unsafe` source guard):** Strips comments, strings, raw strings, and char literals across all `12` modules + thin barrel `AuditedMultitask.lean`, rejecting `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp`.

---

## 7. 12-Module Acyclic Dependency DAG & Synchronized Checksums

All 12 declaration modules are strictly acyclic and stay below `1,900` lines each (`0` non-module-system warnings; `AuditedMultitask.lean` is a `24`-line / `878`-byte zero-declaration root barrel excluded from `leanchecker`; `Challenge.lean` is `277` lines / `19,336` bytes / `sha256[:16] = 1ec4eeddc2425da3` and `Solution.lean` is `10` lines / `318` bytes / `sha256[:16] = 136a8efc4eb9c96f`).

| # | Module (`AuditedMultitask/`) | Direct Local Imports | Lines | Bytes | `src_thm` | `kernel_thm` | `sha256[:16]` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 0 | `Statement.lean` | *(none — 9 `Mathlib.*` only)* | `795` | `45,679` | `0` | `0` | `4aa013c7a4798527` |
| 1 | `Core.lean` | `Statement` | `1,594` | `80,421` | `43` | `53` | `0cfce690f591cdc1` |
| 2 | `PoSep.lean` | `Statement`, `Core` | `1,357` | `69,472` | `34` | `34` | `b98338d140493e82` |
| 3 | `AdaptGap.lean` | `Statement`, `Core` | `451` | `23,022` | `12` | `12` | `a2b160aad29f011d` |
| 4 | `Russo.lean` | `Statement`, `Core` | `1,322` | `72,057` | `33` | `33` | `1263c11e939f6cf9` |
| 5 | `PhaseBase.lean` | `Statement` | `841` | `44,711` | `21` | `21` | `c50bdc3e2e1b882a` |
| 6 | `PhaseMain.lean` | `Statement`, `Core`, `PoSep`, `PhaseBase` | `1,527` | `82,374` | `23` | `23` | `1022afb62cd8a07d` |
| 7 | `TP2.lean` | `Statement`, `Core` | `1,892` | `98,123` | `37` | `37` | `71277f1730467e25` |
| 8 | `TwoConstraint.lean` | `Statement`, `Core`, `TP2` | `706` | `35,503` | `12` | `12` | `7dca5fbc31a56769` |
| 9 | `Complexity.lean` | `Statement`, `Core` | `1,176` | `62,763` | `17` | `17` | `eb7a7b6d66fe2f51` |
| 10 | `NonVacuity.lean` | `Statement`, `Core`, `PoSep`, `AdaptGap`, `Russo`, `PhaseMain`, `TP2`, `TwoConstraint`, `Complexity` | `287` | `14,205` | `18` | `18` | `0c6829eb23fa5f00` |
| 11 | `Master.lean` | all 11 modules above | `141` | `7,900` | `7` | `7` | `46fde7883a9c7e1a` |
| — | **Total (12 declaration modules)** | — | **`12,089`** | **`636,230`** | **`257`** | **`267`** | — |
| — | `AuditedMultitask.lean` (thin barrel) | all 12 modules | `24` | `878` | `0` | `0` | `b1ac5d8548923ad2` |
| — | **Total (13 exported `.lean` files)** | — | **`12,113`** | **`637,108`** | **`257`** | **`267`** | — |

*(Across all 12 declaration modules, total kernel declarations are `1,570` = `447` non-internal + `949` internal compiler-auxiliary theorems + `174` internal non-theorem auxiliaries.)*
