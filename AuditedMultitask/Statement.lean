module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.W.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Proof-Free Formal Specification (`AuditedMultitask/Statement.lean`)

This single proof-free specification module isolates every mathematical definition,
foundational/classical-anchor baseline property, and standalone headline breakthrough
specification for *Audited Multitask Contracts under Verification Bottlenecks* (AMC-VB).

It uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(`theorem` / `lemma` / `example` / `by` count = `0`), verified independently by Tier 0 `.olean` isolation in `scripts/check_axioms.lean`.
Every top-level `: Prop` specification is proved verbatim in `AuditedMultitask/Master.lean`.

### Canonical Anchors & Classical Attribution Lock
- **A1:** P. Dütting, T. Ezra, M. Feldman, T. Kesselheim, *Combinatorial Contracts*,
  FOCS 2021 / *SICOMP* (`arXiv:2109.14260v2`, `sha256: 3883ef311b436a11`).
- **A2:** E. Saig, T. Garbuz, A. D. Procaccia, I. Talgam-Cohen, J. Tucker-Foltz,
  *Adaptive Contracts for Cost-Effective AI Delegation*, ICML 2026
  (`arXiv:2603.17212v2`, `sha256: 217edcc64e1f59b7`).
- **A3:** E. Saig, I. Talgam-Cohen, Y. Tolkowsky,
  *Multitask Contracts: Realizing the Value of Bundling*, Dec 2026
  (`arXiv:2612.06008v1`, `sha256: 11e4630fb9d27744`).
- **Classical baselines separated into `FoundationSpec` (for transparent scope attribution):**
  Laux (2001) full-observation `k = m` benchmark, separable single-task audit optima,
  Mitten (1960) / Simon–Kadane (1975) screening adjacent-swap rule, and classical
  costly-state-verification distinctions (Townsend 1979; Border–Sobel 1987; Mookherjee–Png 1989;
  Dye 1986; Bond–Gomes 2009).

### Standalone Headline Breakthrough Specifications (`MainTheorem1Spec`–`MainTheorem4Spec`)
1. **`MainTheorem1Spec`:** Universal adaptive-to-non-adaptive `Min-Pay` collapse (`B = ∞`),
   exact audit-constrained `PoSep_MinPay(m, k) = PoSep_MinBudget(m, k) = k` under general
   `SeparableAuditContract`, strict finite-`B` adaptivity separation (`m = 3, k = 2`, ratio `→ 3/2`,
   universal `≤ k`), and division-free fail-fast sequential AoN verification savings.
2. **`MainTheorem2Spec`:** Universal Budget–Verification Uncertainty Principle (`B · D_K ≥ ∑ v_i c_i / (p_i - q_i)`)
   with exact spot-audit tightness and finite-`B` Stackelberg equilibrium attainment, exact
   Russo–Abel binomial-mode barrier & Stirling-free algebraic peak bound `b*(n, p) ≤ 2 / √(n p (1-p) + 1)`,
   and exact 3-regime anti-bundling phase diagram (`p + q ≥ 1`) + unconditional adaptive threshold
   + low-reliability reversal (`p + q < 1`).
3. **`MainTheorem3Spec`:** Division-free Hypergeometric-Binomial `TP_2` (MLRP), randomized
   `k`-audit threshold optimality (`Min-Budget` & `Budgeted Min-Pay`, including `p = 1`),
   guarded exact second-difference identity, and self-contained 2-constraint IC reduction
   for all `1 ≤ k ≤ m`.
4. **`MainTheorem4Spec`:** IC-slack submodularity, exact `k = 2` `s`-`t` Min-Cut identity,
   `k = 1` closed form, explicit `m = 5, k = 2` non-prefix binding witness (`154/15 < 34/3`),
   and exact `HasPartition ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)` NP-hardness equivalence.
-/

@[expose] public section

namespace AuditedMultitask

open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Canonical Model Definitions (Conservative Extension of A1/A2/A3) -/

/-- Pure-data `m`-task binary-effort, binary-outcome multitask instance (`A3 §2`).
    Well-formedness (`c i > 0`, `0 ≤ q i < p i ≤ 1`) is isolated in `MultitaskInstance.Valid`. -/
structure MultitaskInstance (m : ℕ) where
  c : Fin m → ℝ
  p : Fin m → ℝ
  q : Fin m → ℝ

/-- Validity of an `m`-task independent multitask instance (`c_i > 0`, `0 ≤ q_i < p_i ≤ 1`). -/
def MultitaskInstance.Valid {m : ℕ} (I : MultitaskInstance m) : Prop :=
  (∀ i, 0 < I.c i) ∧ (∀ i, 0 ≤ I.q i) ∧ (∀ i, I.q i < I.p i) ∧ (∀ i, I.p i ≤ 1)

/-- Pure-data identical-task parameters `(c, p, q)`. -/
structure IdenticalParams where
  c : ℝ
  p : ℝ
  q : ℝ

/-- Validity of identical-task parameters (`c > 0`, `0 ≤ q < p ≤ 1`). -/
def IdenticalParams.Valid (P : IdenticalParams) : Prop :=
  0 < P.c ∧ 0 ≤ P.q ∧ P.q < P.p ∧ P.p ≤ 1

/-- Lift identical parameters to an `m`-task `MultitaskInstance`. -/
def IdenticalParams.toMultitask (P : IdenticalParams) (m : ℕ) : MultitaskInstance m where
  c := fun _ => P.c
  p := fun _ => P.p
  q := fun _ => P.q

/-- Likelihood ratio `ρ = q / p ∈ [0, 1)` for identical parameters. -/
noncomputable def IdenticalParams.rho (P : IdenticalParams) : ℝ := P.q / P.p

/-- Likelihood ratio `ρ_i = q_i / p_i ∈ [0, 1)` for task `i` (never `0/0` when `I.Valid`). -/
noncomputable def MultitaskInstance.rho {m : ℕ} (I : MultitaskInstance m) (i : Fin m) : ℝ :=
  I.q i / I.p i

/-- Additive effort cost `c(S) = ∑_{i ∈ S} c_i` (`A1/A3`). -/
def MultitaskInstance.effortCost {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) : ℝ :=
  ∑ i ∈ S, I.c i

/-- Cost saved when shirking outside `S`: `c(K) - c(S) = ∑_{i ∈ K \ S} c_i`. -/
def MultitaskInstance.shirkCost {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) : ℝ :=
  ∑ i ∈ Finset.univ \ S, I.c i

/-- Success probability of task `i` under agent effort subset `S ⊆ K`. -/
def MultitaskInstance.succProb {m : ℕ} (I : MultitaskInstance m)
    (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ S then I.p i else I.q i

/-- Probability of observing success subset `Y ⊆ A` when auditing `A` under effort `S`. -/
def MultitaskInstance.obsProb {m : ℕ} (I : MultitaskInstance m)
    (S A Y : Finset (Fin m)) : ℝ :=
  ∏ i ∈ A, (if i ∈ Y then I.succProb S i else 1 - I.succProb S i)

/-- A feasible audit family `F ⊆ 2^K` is downward-closed (and nonempty, hence contains `∅`). -/
def IsDownwardClosed {m : ℕ} (F : Finset (Finset (Fin m))) : Prop :=
  F.Nonempty ∧ ∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F

/-- Uniform verification capacity family `F_k = {A ⊆ K : |A| ≤ k}`. -/
def uniformAuditFamily (m k : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ k)

/-- Heterogeneous integer verification budget family `F_V = {A ⊆ K : ∑_{i ∈ A} v_i ≤ V}`. -/
def budgetAuditFamily {m : ℕ} (v : Fin m → ℕ) (V : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun A : Finset (Fin m) => ∑ i ∈ A, v i ≤ V)

/-- Node operator for a randomized adaptive audit decision tree (`leaf`, `query`, `chance`). -/
inductive AuditOp (m : ℕ) : Type
  | leaf (pay : ℝ) : AuditOp m
  | query (i : Fin m) : AuditOp m
  | chance (n : ℕ) (w : Fin n → ℝ) : AuditOp m

/-- Branching arity of each `AuditOp` node (`0` for leaf, `Bool` for query, `Fin n` for chance). -/
def AuditArity {m : ℕ} : AuditOp m → Type
  | .leaf _ => PEmpty
  | .query _ => Bool
  | .chance n _ => Fin n

/-- Randomized adaptive audit decision tree, realized as `WType (@AuditArity m)` so every
    node is built strictly via `leaf`, `query`, or `chance`. -/
abbrev AuditTree (m : ℕ) : Type := WType (@AuditArity m)

/-- Leaf constructor paying `pay : ℝ`. -/
def AuditTree.leaf {m : ℕ} (pay : ℝ) : AuditTree m :=
  ⟨.leaf pay, PEmpty.elim⟩

/-- Adaptive query constructor auditing task `i` and branching on `Bool` outcome (`true` = success). -/
def AuditTree.query {m : ℕ} (i : Fin m) (onSucc onFail : AuditTree m) : AuditTree m :=
  ⟨.query i, fun (b : Bool) => cond b onSucc onFail⟩

/-- Behavioral chance-node constructor mixing `n` subtrees with weights `w`. -/
def AuditTree.chance {m : ℕ} (n : ℕ) (w : Fin n → ℝ) (branch : Fin n → AuditTree m) : AuditTree m :=
  ⟨.chance n w, branch⟩

/-- Distinct-task & family-feasibility path invariant from already-visited set `visited`:
    every `query i` enforces `i ∉ visited` and `insert i visited ∈ F`, and every `chance`
    node enforces a valid probability distribution (`w ≥ 0`, `∑ w = 1`). -/
def AuditTree.ValidAt {m : ℕ} (F : Finset (Finset (Fin m))) :
    Finset (Fin m) → AuditTree m → Prop
  | _, ⟨.leaf _, _⟩ => True
  | visited, ⟨.query i, ch⟩ =>
      i ∉ visited ∧ insert i visited ∈ F ∧
      AuditTree.ValidAt F (insert i visited) (ch true) ∧
      AuditTree.ValidAt F (insert i visited) (ch false)
  | visited, ⟨.chance _ w, ch⟩ =>
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      ∀ j, AuditTree.ValidAt F visited (ch j)

/-- Root validity `AuditTree.Valid F T`: static distinct-task path invariant starting from `∅`. -/
def AuditTree.Valid {m : ℕ} (F : Finset (Finset (Fin m))) (T : AuditTree m) : Prop :=
  T.ValidAt F ∅

/-- Expected transfer paid by adaptive tree `T` under agent effort subset `S ⊆ K`. -/
def AuditTree.expectedPay {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) :
    AuditTree m → ℝ
  | ⟨.leaf pay, _⟩ => pay
  | ⟨.query i, ch⟩ =>
      I.succProb S i * expectedPay I S (ch true) + (1 - I.succProb S i) * expectedPay I S (ch false)
  | ⟨.chance _ w, ch⟩ =>
      ∑ j, w j * expectedPay I S (ch j)

/-- Expected additive verification cost incurred by adaptive tree `T` under effort `S`. -/
def AuditTree.expectedAuditCost {m : ℕ} (I : MultitaskInstance m)
    (v : Fin m → ℝ) (S : Finset (Fin m)) : AuditTree m → ℝ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.query i, ch⟩ =>
      v i + I.succProb S i * expectedAuditCost I v S (ch true) +
        (1 - I.succProb S i) * expectedAuditCost I v S (ch false)
  | ⟨.chance _ w, ch⟩ =>
      ∑ j, w j * expectedAuditCost I v S (ch j)

/-- Probability that task `target` is audited along a random execution of `T` under effort `S`. -/
def AuditTree.auditProb {m : ℕ} (I : MultitaskInstance m)
    (S : Finset (Fin m)) (target : Fin m) : AuditTree m → ℝ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.query i, ch⟩ =>
      if i = target then 1
      else I.succProb S i * auditProb I S target (ch true) +
        (1 - I.succProb S i) * auditProb I S target (ch false)
  | ⟨.chance _ w, ch⟩ =>
      ∑ j, w j * auditProb I S target (ch j)

/-- Limited liability (`t(ℓ) ≥ 0` at every leaf `ℓ` of `T`). -/
def AuditTree.NonnegPay {m : ℕ} : AuditTree m → Prop
  | ⟨.leaf pay, _⟩ => 0 ≤ pay
  | ⟨.query _, ch⟩ => NonnegPay (ch true) ∧ NonnegPay (ch false)
  | ⟨.chance _ _, ch⟩ => ∀ j, NonnegPay (ch j)

/-- Per-outcome transfer cap (`0 ≤ t(ℓ) ≤ B` at every leaf `ℓ` of `T`). -/
def AuditTree.BoundedPay {m : ℕ} (B : ℝ) : AuditTree m → Prop
  | ⟨.leaf pay, _⟩ => 0 ≤ pay ∧ pay ≤ B
  | ⟨.query _, ch⟩ => BoundedPay B (ch true) ∧ BoundedPay B (ch false)
  | ⟨.chance _ _, ch⟩ => ∀ j, BoundedPay B (ch j)

/-- Incentive compatibility for full effort `K`: `E_K[t] - c(K) ≥ E_S[t] - c(S)` for all `S ⊆ K`. -/
def TreeImplementsFullEffort {m : ℕ} (I : MultitaskInstance m) (T : AuditTree m) : Prop :=
  ∀ S : Finset (Fin m), I.shirkCost S ≤ T.expectedPay I Finset.univ - T.expectedPay I S

/-- Total principal cost under full effort `K`: expected transfer plus expected verification cost. -/
def totalTreeCost {m : ℕ} (I : MultitaskInstance m) (v : Fin m → ℝ) (T : AuditTree m) : ℝ :=
  T.expectedPay I Finset.univ + T.expectedAuditCost I v Finset.univ

/-- Pure-data non-adaptive randomized audited contract `(μ, t)`. -/
structure NonAdaptiveContract (m : ℕ) where
  μ : Finset (Fin m) → ℝ
  t : Finset (Fin m) → Finset (Fin m) → ℝ

/-- Validity of non-adaptive contract `C` over family `F`: `μ ∈ Δ(F)` and limited liability `t ≥ 0`. -/
def NonAdaptiveContract.Valid {m : ℕ} (F : Finset (Finset (Fin m)))
    (C : NonAdaptiveContract m) : Prop :=
  (∀ A, 0 ≤ C.μ A) ∧
  (∀ A, A ∉ F → C.μ A = 0) ∧
  (∑ A ∈ F, C.μ A = 1) ∧
  (∀ A ∈ F, ∀ Y ∈ A.powerset, 0 ≤ C.t A Y)

/-- Expected transfer of non-adaptive contract `C` under effort subset `S ⊆ K`. -/
def NonAdaptiveContract.expectedPay {m : ℕ} (I : MultitaskInstance m)
    (S : Finset (Fin m)) (C : NonAdaptiveContract m) : ℝ :=
  ∑ A : Finset (Fin m), C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y

/-- Expected additive verification cost of non-adaptive contract `C`. -/
def NonAdaptiveContract.expectedAuditCost {m : ℕ}
    (v : Fin m → ℝ) (C : NonAdaptiveContract m) : ℝ :=
  ∑ A : Finset (Fin m), C.μ A * ∑ i ∈ A, v i

/-- Per-outcome transfer cap `t(A, Y) ≤ B` for every `A ∈ F` and observable `Y ⊆ A`. -/
def NonAdaptiveContract.BoundedBy {m : ℕ} (F : Finset (Finset (Fin m)))
    (B : ℝ) (C : NonAdaptiveContract m) : Prop :=
  ∀ A ∈ F, ∀ Y ∈ A.powerset, C.t A Y ≤ B

/-- All-or-nothing (AoN) property: transfers are zero unless every audited task succeeds (`Y = A`). -/
def NonAdaptiveContract.IsAoN {m : ℕ} (F : Finset (Finset (Fin m)))
    (C : NonAdaptiveContract m) : Prop :=
  ∀ A ∈ F, ∀ Y ∈ A.powerset, Y ≠ A → C.t A Y = 0

/-- Full-effort incentive compatibility for a non-adaptive contract `C`. -/
def NonAdaptiveContract.ImplementsFullEffort {m : ℕ}
    (I : MultitaskInstance m) (C : NonAdaptiveContract m) : Prop :=
  ∀ S : Finset (Fin m), I.shirkCost S ≤ C.expectedPay I Finset.univ - C.expectedPay I S

/-- Total principal cost of non-adaptive contract `C` under full effort `K`. -/
def totalNonAdaptCost {m : ℕ} (I : MultitaskInstance m)
    (v : Fin m → ℝ) (C : NonAdaptiveContract m) : ℝ :=
  C.expectedPay I Finset.univ + C.expectedAuditCost v

/-- Pure-data general separable audited contract over arbitrary `μ ∈ Δ(F)` with per-task
    transfers `tTask A i b` depending only on `A`, `i ∈ A`, and task `i`'s outcome `b : Bool`. -/
structure SeparableAuditContract (m : ℕ) where
  μ : Finset (Fin m) → ℝ
  tTask : Finset (Fin m) → Fin m → Bool → ℝ

/-- Validity of separable audited contract `C` over family `F`: `μ ∈ Δ(F)` and per-task `tTask ≥ 0`. -/
def SeparableAuditContract.Valid {m : ℕ} (F : Finset (Finset (Fin m)))
    (C : SeparableAuditContract m) : Prop :=
  (∀ A, 0 ≤ C.μ A) ∧
  (∀ A, A ∉ F → C.μ A = 0) ∧
  (∑ A ∈ F, C.μ A = 1) ∧
  (∀ A ∈ F, ∀ i ∈ A, ∀ b : Bool, 0 ≤ C.tTask A i b)

/-- Additive total transfer `∑_{i ∈ A} t_i(A, Y_i)` of a separable audited contract. -/
def SeparableAuditContract.totalTransfer {m : ℕ}
    (C : SeparableAuditContract m) (A Y : Finset (Fin m)) : ℝ :=
  ∑ i ∈ A, if i ∈ Y then C.tTask A i true else C.tTask A i false

/-- Expected payment of a separable audited contract under effort subset `S ⊆ K`. -/
def SeparableAuditContract.expectedPay {m : ℕ} (I : MultitaskInstance m)
    (S : Finset (Fin m)) (C : SeparableAuditContract m) : ℝ :=
  ∑ A : Finset (Fin m), C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.totalTransfer A Y

/-- Per-outcome transfer cap `∑_{i ∈ A} t_i(A, Y_i) ≤ B` for a separable audited contract. -/
def SeparableAuditContract.BoundedBy {m : ℕ} (F : Finset (Finset (Fin m)))
    (B : ℝ) (C : SeparableAuditContract m) : Prop :=
  ∀ A ∈ F, ∀ Y ∈ A.powerset, C.totalTransfer A Y ≤ B

/-- Full-effort incentive compatibility for a separable audited contract. -/
def SeparableAuditContract.ImplementsFullEffort {m : ℕ}
    (I : MultitaskInstance m) (C : SeparableAuditContract m) : Prop :=
  ∀ S : Finset (Fin m), I.shirkCost S ≤ C.expectedPay I Finset.univ - C.expectedPay I S

/-- Exact separable `Min-Pay` benchmark `∑_i c_i / (1 - ρ_i)`. -/
noncomputable def sepMinPayOpt {m : ℕ} (I : MultitaskInstance m) : ℝ :=
  ∑ i : Fin m, I.c i / (1 - I.rho i)

/-- Exact separable `Min-Budget` benchmark `∑_i c_i / (p_i - q_i)`. -/
noncomputable def sepMinBudgetOpt {m : ℕ} (I : MultitaskInstance m) : ℝ :=
  ∑ i : Fin m, I.c i / (I.p i - I.q i)

/-- Exact `Min-Pay` LP feasibility (`LP_MinPay(F)`): nonnegative weights `w` supported on `F`
    satisfying every shirk-set IC constraint `∑_{A ∈ F} w_A (1 - ∏_{i ∈ A \ S} ρ_i) ≥ c(K) - c(S)`. -/
def MinPayLPFeasible {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (w : Finset (Fin m) → ℝ) : Prop :=
  (∀ A, 0 ≤ w A) ∧
  (∀ A, A ∉ F → w A = 0) ∧
  ∀ S : Finset (Fin m),
    I.shirkCost S ≤ ∑ A ∈ F, w A * (1 - ∏ i ∈ A \ S, I.rho i)

/-! ### 2. Auxiliary Combinatorial, Distributional, Min-Cut & Decision-Problem Definitions -/

/-- Exact Binomial PMF `b_{n, p}(j) = C(n, j) p^j (1 - p)^{n - j}` (`0` for `j > n`). -/
def binomPMF (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Recursive maximum of `f` over `{0, ..., n}` (proof-free helper for `binomPeak`). -/
def maxOnRange (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => max (maxOnRange f n) (f (n + 1))

/-- Maximum Binomial probability `b*(n, p) = max_{0 ≤ j ≤ n} b_{n, p}(j)`. -/
def binomPeak (n : ℕ) (p : ℝ) : ℝ :=
  maxOnRange (binomPMF n p) n

/-- Total variation distance `TV(Bin(k, p), Bin(k, q))`. -/
noncomputable def binomTV (k : ℕ) (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), |binomPMF k p j - binomPMF k q j|

/-- Exact Binomial convolution PMF of `Bin(j, p) * Bin(r, q)` at `s`. -/
def binomConvPMF (j r : ℕ) (p q : ℝ) (s : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (s + 1), binomPMF j p x * binomPMF r q (s - x)

/-- Hypergeometric-Binomial success-count PMF `P^{(m, k)}_ell(N_A = s)` when auditing a uniform
    `k`-subset of `m` identical tasks out of which `ell` receive effort (`p`) and `m - ell` shirk (`q`). -/
noncomputable def hyperBinomPMF (m k ell : ℕ) (p q : ℝ) (s : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1),
    ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
      binomConvPMF j (k - j) p q s) / (Nat.choose m k : ℝ)

/-- Upper tail `F^{(m, k)}_s(ell) = Pr_ell(N_A ≥ s)` of the Hypergeometric-Binomial distribution. -/
noncomputable def hyperBinomTail (m k ell : ℕ) (p q : ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc s k, hyperBinomPMF m k ell p q r

/-- Randomized `k`-audit threshold contract `(s, α)` at budget `B`: uniform audit over `k`-subsets,
    paying `B` when `|Y| > s`, `α B` when `|Y| = s`, and `0` when `|Y| < s`. -/
def IsThresholdContract {m : ℕ} (k : ℕ) (B : ℝ) (s : ℕ) (α : ℝ)
    (C : NonAdaptiveContract m) : Prop :=
  s ≤ k ∧ 0 ≤ α ∧ α ≤ 1 ∧
  (∀ A, C.μ A = if A.card = k then (1 : ℝ) / (Nat.choose m k : ℝ) else 0) ∧
  (∀ A ∈ uniformAuditFamily m k, A.card = k → ∀ Y ∈ A.powerset,
    C.t A Y = if s < Y.card then B else if Y.card = s then α * B else 0)

/-- Sequential fail-fast AoN expected verification cost along an ordered list `L` of tasks. -/
def failFastSeqCost {m : ℕ} (I : MultitaskInstance m) (v : Fin m → ℝ) : List (Fin m) → ℝ
  | [] => 0
  | i :: rest => v i + I.p i * failFastSeqCost I v rest

/-- IC slack function `g_w(T)` on shirk set `T = K \ S` for `Min-Pay` LP weights `w`. -/
noncomputable def icSlack {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (w : Finset (Fin m) → ℝ) (T : Finset (Fin m)) : ℝ :=
  (∑ A ∈ F, w A * (1 - ∏ i ∈ A ∩ T, I.rho i)) - ∑ i ∈ T, I.c i

/-- Linear vertex weight `d_i` in the exact `k = 2` `s`-`t` Min-Cut reduction of `icSlack`. -/
noncomputable def minCutVertexWeight {m : ℕ} (I : MultitaskInstance m)
    (w : Finset (Fin m) → ℝ) (i : Fin m) : ℝ :=
  w {i} * (1 - I.rho i) +
    (∑ j ∈ Finset.univ.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) - I.c i

/-- Nonnegative symmetric pairwise cut capacity `e_{ij} = (1/2) w({i, j}) (1 - ρ_i)(1 - ρ_j)`. -/
noncomputable def minCutEdgeWeight {m : ℕ} (I : MultitaskInstance m)
    (w : Finset (Fin m) → ℝ) (i j : Fin m) : ℝ :=
  if i = j then 0 else w {i, j} * (1 - I.rho i) * (1 - I.rho j) / 2

/-- Total `s`-`t` cut capacity `Cap({s} ∪ T, (K \ T) ∪ {t})` for the `k = 2` separation graph. -/
noncomputable def stCutCap {m : ℕ} (I : MultitaskInstance m)
    (w : Finset (Fin m) → ℝ) (T : Finset (Fin m)) : ℝ :=
  (∑ i ∈ Finset.univ \ T, max (-minCutVertexWeight I w i) 0) +
  (∑ i ∈ T, max (minCutVertexWeight I w i) 0) +
  (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, minCutEdgeWeight I w i j)

/-- Exact `Partition` decision predicate: `∃ U ⊆ {0, ..., n - 1}, ∑_{i ∈ U} a_i = H`. -/
def HasPartition {n : ℕ} (a : Fin n → ℕ) (H : ℕ) : Prop :=
  ∃ U : Finset (Fin n), ∑ i ∈ U, a i = H

/-- Predicate identifying the 3-task rational adaptivity-gap family `I(δ)` (`0 < δ < 1/8`). -/
def IsAdaptGapInstance (δ : ℝ) (I : MultitaskInstance 3) : Prop :=
  I.c 0 = δ ∧ I.p 0 = 1 / 2 ∧ I.q 0 = 1 / 2 - δ ∧
  I.c 1 = δ / 2 ∧ I.p 1 = 1 ∧ I.q 1 = 1 - δ ∧
  I.c 2 = δ / 2 ∧ I.p 2 = δ ∧ I.q 2 = 0

/-- Predicate identifying the `m = 5, k = 2` non-prefix binding instance (`c=(1,1,2,1,4)`,
    `p_i = 1`, `q = ρ = (1/4, 1/2, 1/4, 3/4, 1/2)`). -/
def IsNonPrefixInstance (I : MultitaskInstance 5) : Prop :=
  I.c 0 = 1 ∧ I.c 1 = 1 ∧ I.c 2 = 2 ∧ I.c 3 = 1 ∧ I.c 4 = 4 ∧
  (∀ i, I.p i = 1) ∧
  I.q 0 = 1 / 4 ∧ I.q 1 = 1 / 2 ∧ I.q 2 = 1 / 4 ∧ I.q 3 = 3 / 4 ∧ I.q 4 = 1 / 2

/-- Predicate identifying the `Partition → Min-Pay` reduction instance (`ε = 1 / (4 H^3)`). -/
def IsPartitionInstance {n : ℕ} (a : Fin n → ℕ) (H : ℕ) (I : MultitaskInstance n) : Prop :=
  let eps : ℝ := 1 / (4 * (H : ℝ) ^ 3)
  ∀ i : Fin n, I.c i = eps * (a i : ℝ) ∧ I.p i = 1 ∧ I.q i = 1 - eps * (a i : ℝ)

/-- Predicate identifying the low-reliability reversal instance (`m = 3, c = 1, p = 1/2, q = 1/4`). -/
def IsLowRelParams (P : IdenticalParams) : Prop :=
  P.c = 1 ∧ P.p = 1 / 2 ∧ P.q = 1 / 4

/-- Prefix or suffix effort subset of `Fin 5` (relative to stand-alone order `0 < 1 < 2 < 3 < 4`). -/
def IsPrefixOrSuffix5 (S : Finset (Fin 5)) : Prop :=
  (∃ r : ℕ, r ≤ 5 ∧ S = Finset.univ.filter (fun i : Fin 5 => i.val < r)) ∨
  (∃ r : ℕ, r ≤ 5 ∧ S = Finset.univ.filter (fun i : Fin 5 => r ≤ i.val))

/-! ### 3. Foundational & Classical-Anchor Recovery Spec (Separated from Main Theorems) -/

/-- Foundational sanity, exact recovery of Canonical Anchor `A3` (`k = m`), general separable
    contract optima, and classical Mitten (1960) / Simon–Kadane (1975) adjacent-swap rule.
    Explicitly separated from `MainTheorem1Spec`–`MainTheorem4Spec` for transparent scope attribution. -/
def FoundationSpec : Prop :=
  -- (F1) Observation probability normalization & nonnegativity
  (∀ (m : ℕ) (I : MultitaskInstance m) (S A : Finset (Fin m)),
    I.Valid →
    (∀ Y ∈ A.powerset, 0 ≤ I.obsProb S A Y) ∧
    ∑ Y ∈ A.powerset, I.obsProb S A Y = 1) ∧
  -- (F2) Exact embedding of every non-adaptive contract into `AuditTree`
  (∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (v : Fin m → ℝ) (C : NonAdaptiveContract m),
    I.Valid → IsDownwardClosed F → C.Valid F →
    ∃ T : AuditTree m,
      T.Valid F ∧ T.NonnegPay ∧
      (∀ B, C.BoundedBy F B → T.BoundedPay B) ∧
      (∀ S, T.expectedPay I S = C.expectedPay I S) ∧
      T.expectedAuditCost I v Finset.univ = C.expectedAuditCost v) ∧
  -- (F3) Exact recovery of `A3` (`k = m` full observation) and Laux (2001) formula `mc/(1-ρ^m)`
  (∀ (m : ℕ) (P : IdenticalParams), P.Valid → 1 ≤ m →
    uniformAuditFamily m m = Finset.univ ∧
    (∀ T : AuditTree m,
      T.Valid Finset.univ → T.NonnegPay → TreeImplementsFullEffort (P.toMultitask m) T →
      (m : ℝ) * P.c / (1 - P.rho ^ m) ≤ T.expectedPay (P.toMultitask m) Finset.univ) ∧
    (∃ C : NonAdaptiveContract m,
      C.Valid Finset.univ ∧ C.IsAoN Finset.univ ∧ C.ImplementsFullEffort (P.toMultitask m) ∧
      C.expectedPay (P.toMultitask m) Finset.univ = (m : ℝ) * P.c / (1 - P.rho ^ m))) ∧
  -- (F4) General `SeparableAuditContract` exact `Min-Pay` and `Min-Budget` optima
  (∀ (m k : ℕ) (I : MultitaskInstance m), I.Valid → 1 ≤ k → k ≤ m →
    (∀ C : SeparableAuditContract m,
      C.Valid (uniformAuditFamily m k) → C.ImplementsFullEffort I →
      sepMinPayOpt I ≤ C.expectedPay I Finset.univ) ∧
    (∃ C : SeparableAuditContract m,
      C.Valid (uniformAuditFamily m k) ∧ C.ImplementsFullEffort I ∧
      C.expectedPay I Finset.univ = sepMinPayOpt I) ∧
    (∀ (B : ℝ) (C : SeparableAuditContract m),
      C.Valid (uniformAuditFamily m k) → C.BoundedBy (uniformAuditFamily m k) B →
      C.ImplementsFullEffort I → sepMinBudgetOpt I ≤ B) ∧
    (∃ C : SeparableAuditContract m,
      C.Valid (uniformAuditFamily m k) ∧
      C.BoundedBy (uniformAuditFamily m k) (sepMinBudgetOpt I) ∧
      C.ImplementsFullEffort I)) ∧
  -- (F5) Classical Mitten (1960) / Simon–Kadane (1975) adjacent-swap rule for fail-fast screening
  (∀ (m : ℕ) (I : MultitaskInstance m) (v : Fin m → ℝ) (i j : Fin m)
    (pre suf : List (Fin m)),
    I.Valid → v i * (1 - I.p j) ≤ v j * (1 - I.p i) →
    failFastSeqCost I v (pre ++ [i, j] ++ suf) ≤ failFastSeqCost I v (pre ++ [j, i] ++ suf))

/-! ### 4. Standalone Headline Theorem Specifications -/

/-- **Main Theorem 1:**
    - `(1a)` Universal adaptive-to-non-adaptive `Min-Pay` collapse (`B = ∞`) to `LP_MinPay(F)`
      and AoN non-adaptive contracts for every heterogeneous instance and downward-closed `F`.
    - `(1b)` Exact identical-task closed form `mc / (1 - ρ^k)` and exact audit-constrained
      `PoSep_MinPay(m, k) = PoSep_MinBudget(m, k) = k` under general `SeparableAuditContract`.
    - `(1c)` Strict finite-`B` adaptivity separation (`m = 3, k = 2`, ratio `→ 3/2`, universal `≤ k`)
      and division-free fail-fast sequential AoN verification savings (`v ∑_{r < k} p^r`). -/
def MainTheorem1Spec : Prop :=
  -- (1a) Universal Adaptive-to-Non-Adaptive Min-Pay Collapse
  (∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m))),
    I.Valid → IsDownwardClosed F →
    (∀ T : AuditTree m, T.Valid F → T.NonnegPay → TreeImplementsFullEffort I T →
      ∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w ∧
        ∑ A ∈ F, w A = T.expectedPay I Finset.univ) ∧
    (∀ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w →
      ∃ C : NonAdaptiveContract m, C.Valid F ∧ C.IsAoN F ∧ C.ImplementsFullEffort I ∧
        C.expectedPay I Finset.univ = ∑ A ∈ F, w A)) ∧
  -- (1b) Identical-task closed form & exact PoSep_MinPay(m, k) = PoSep_MinBudget(m, k) = k
  (∀ (m k : ℕ) (P : IdenticalParams), P.Valid → 1 ≤ k → k ≤ m →
    (∀ T : AuditTree m,
      T.Valid (uniformAuditFamily m k) → T.NonnegPay →
      TreeImplementsFullEffort (P.toMultitask m) T →
      (m : ℝ) * P.c / (1 - P.rho ^ k) ≤ T.expectedPay (P.toMultitask m) Finset.univ) ∧
    (∃ C : NonAdaptiveContract m,
      C.Valid (uniformAuditFamily m k) ∧ C.IsAoN (uniformAuditFamily m k) ∧
      C.ImplementsFullEffort (P.toMultitask m) ∧
      C.expectedPay (P.toMultitask m) Finset.univ = (m : ℝ) * P.c / (1 - P.rho ^ k))) ∧
  (∀ (m k : ℕ) (I : MultitaskInstance m), I.Valid → 1 ≤ k → k ≤ m →
    (∀ T : AuditTree m,
      T.Valid (uniformAuditFamily m k) → T.NonnegPay → TreeImplementsFullEffort I T →
      sepMinPayOpt I ≤ (k : ℝ) * T.expectedPay I Finset.univ) ∧
    (∀ (B : ℝ) (T : AuditTree m),
      T.Valid (uniformAuditFamily m k) → T.BoundedPay B → TreeImplementsFullEffort I T →
      sepMinBudgetOpt I ≤ (k : ℝ) * B)) ∧
  (∀ (m k : ℕ) (ε : ℝ), 1 ≤ k → k ≤ m → 0 < ε →
    (∃ (I : MultitaskInstance m) (C : NonAdaptiveContract m),
      I.Valid ∧ C.Valid (uniformAuditFamily m k) ∧
      C.ImplementsFullEffort I ∧ 0 < C.expectedPay I Finset.univ ∧
      ((k : ℝ) - ε) * C.expectedPay I Finset.univ < sepMinPayOpt I) ∧
    (∃ (I : MultitaskInstance m) (B : ℝ) (C : NonAdaptiveContract m),
      I.Valid ∧ 0 < B ∧ C.Valid (uniformAuditFamily m k) ∧
      C.BoundedBy (uniformAuditFamily m k) B ∧ C.ImplementsFullEffort I ∧
      ((k : ℝ) - ε) * B < sepMinBudgetOpt I)) ∧
  -- (1c) Finite-budget adaptivity separation (m = 3, k = 2, → 3/2), universal ≤ k, fail-fast savings
  (∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
    (∃ I : MultitaskInstance 3, I.Valid ∧ IsAdaptGapInstance δ I) ∧
    ∀ I : MultitaskInstance 3, I.Valid → IsAdaptGapInstance δ I →
      (∃ T : AuditTree 3,
        T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (3 / (3 - 4 * δ)) ∧
        TreeImplementsFullEffort I T) ∧
      (∀ (B : ℝ) (C : NonAdaptiveContract 3),
        C.Valid (uniformAuditFamily 3 2) → C.BoundedBy (uniformAuditFamily 3 2) B →
        C.ImplementsFullEffort I → 3 / (2 * (1 + δ)) ≤ B)) ∧
  (∀ (m k : ℕ) (I : MultitaskInstance m) (B : ℝ), I.Valid → 1 ≤ k → k ≤ m → 0 < B →
    (∃ T : AuditTree m,
      T.Valid (uniformAuditFamily m k) ∧ T.BoundedPay B ∧ TreeImplementsFullEffort I T) →
    ∃ C : NonAdaptiveContract m,
      C.Valid (uniformAuditFamily m k) ∧ C.BoundedBy (uniformAuditFamily m k) ((k : ℝ) * B) ∧
      C.ImplementsFullEffort I) ∧
  (∀ (m k : ℕ) (P : IdenticalParams) (v : ℝ), P.Valid → 1 ≤ k → k ≤ m → 0 ≤ v →
    ∃ T : AuditTree m,
      T.Valid (uniformAuditFamily m k) ∧ T.NonnegPay ∧
      TreeImplementsFullEffort (P.toMultitask m) T ∧
      T.expectedPay (P.toMultitask m) Finset.univ = (m : ℝ) * P.c / (1 - P.rho ^ k) ∧
      T.expectedAuditCost (P.toMultitask m) (fun _ => v) Finset.univ =
        v * ∑ r ∈ Finset.range k, P.p ^ r)

/-- **Main Theorem 2:**
    - `(2a)` Universal Budget–Verification Uncertainty Principle, exact 1-task spot-audit
      tightness, and finite-`B` Stackelberg equilibrium attainment over all randomized trees.
    - `(2b)` Stirling-free algebraic binomial peak bound `b*(n, p) ≤ 2 / √(n p (1-p) + 1)`,
      exact Russo–Abel & TV `Min-Budget` barrier (without assuming monotonicity of `t`),
      and exact-`k` AoN exponential budget barrier `mc / (p^k - q^k)`.
    - `(2c)` Exact 3-regime anti-bundling phase diagram (`p + q ≥ 1`, `λ = v / B`),
      unconditional adaptive threshold (`λ ≥ pq / (p - q)`), bounded AoN batch size as
      `m → ∞`, and low-reliability reversal witnesses at `(p, q) = (1/2, 1/4)`. -/
def MainTheorem2Spec : Prop :=
  -- (2a) Universal Budget–Verification Uncertainty Principle, tightness & attainment
  (∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (v : Fin m → ℝ) (B : ℝ) (T : AuditTree m),
    I.Valid → (∀ i, 0 ≤ v i) → 0 ≤ B → T.Valid F → T.BoundedPay B →
    TreeImplementsFullEffort I T →
    ∑ i : Fin m, v i * I.c i / (I.p i - I.q i) ≤
      B * T.expectedAuditCost I v Finset.univ) ∧
  (∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (v : Fin m → ℝ) (B : ℝ),
    I.Valid → 1 ≤ m → IsDownwardClosed F → (∀ i : Fin m, {i} ∈ F) → (∀ i, 0 ≤ v i) →
    sepMinBudgetOpt I ≤ B →
    ∃ T : AuditTree m,
      T.Valid F ∧ T.BoundedPay B ∧ TreeImplementsFullEffort I T ∧
      B * T.expectedAuditCost I v Finset.univ = ∑ i : Fin m, v i * I.c i / (I.p i - I.q i) ∧
      totalTreeCost I v T = ∑ i : Fin m, (I.p i + v i / B) * I.c i / (I.p i - I.q i)) ∧
  (∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (v : Fin m → ℝ) (B : ℝ),
    I.Valid → IsDownwardClosed F → 0 < B → (∀ i, 0 ≤ v i) →
    (∃ T : AuditTree m, T.Valid F ∧ T.BoundedPay B ∧ TreeImplementsFullEffort I T) →
    ∃ Tstar : AuditTree m,
      Tstar.Valid F ∧ Tstar.BoundedPay B ∧ TreeImplementsFullEffort I Tstar ∧
      ∀ T : AuditTree m, T.Valid F → T.BoundedPay B → TreeImplementsFullEffort I T →
        totalTreeCost I v Tstar ≤ totalTreeCost I v T) ∧
  -- (2b) Stirling-free peak bound, Russo–Abel / TV barrier & exact-k AoN separation
  (∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    binomPeak n p ≤ 2 / Real.sqrt ((n : ℝ) * p * (1 - p) + 1)) ∧
  (∀ (m k : ℕ) (P : IdenticalParams) (B : ℝ) (C : NonAdaptiveContract m),
    P.Valid → 1 ≤ k → k ≤ m → P.p < 1 →
    C.Valid (uniformAuditFamily m k) → C.BoundedBy (uniformAuditFamily m k) B →
    C.ImplementsFullEffort (P.toMultitask m) →
    0 < binomPeak (k - 1) P.p ∧
    0 < binomTV k P.p P.q ∧
    (m : ℝ) * P.c / ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p) ≤ B ∧
    (m : ℝ) * P.c / binomTV k P.p P.q ≤ B) ∧
  (∀ (m k : ℕ) (P : IdenticalParams) (B : ℝ) (C : NonAdaptiveContract m),
    P.Valid → 1 ≤ k → k ≤ m →
    C.Valid (uniformAuditFamily m k) → C.IsAoN (uniformAuditFamily m k) →
    (∀ A ∈ uniformAuditFamily m k, C.μ A ≠ 0 → A.card = k) →
    C.BoundedBy (uniformAuditFamily m k) B → C.ImplementsFullEffort (P.toMultitask m) →
    (m : ℝ) * P.c / (P.p ^ k - P.q ^ k) ≤ B) ∧
  -- (2c) Exact 3-regime anti-bundling phase diagram, unconditional threshold & reversal
  (∀ (m : ℕ) (P : IdenticalParams) (v B : ℝ),
    P.Valid → 2 ≤ m → 0 < P.q → P.p < 1 → 0 < v → (m : ℝ) * P.c / (P.p - P.q) ≤ B →
    let lam := v / B
    let k1Cost := (m : ℝ) * P.c * (P.p + lam) / (P.p - P.q)
    (1 ≤ P.p + P.q → P.p * P.q / (1 - P.q) ≤ lam →
      ∀ T : AuditTree m,
        T.Valid Finset.univ → T.BoundedPay B → TreeImplementsFullEffort (P.toMultitask m) T →
        k1Cost ≤ totalTreeCost (P.toMultitask m) (fun _ => v) T) ∧
    (1 ≤ P.p + P.q → P.p * P.q / (2 - P.p - P.q) ≤ lam → lam < P.p * P.q / (1 - P.q) →
      (∀ C : NonAdaptiveContract m,
        C.Valid Finset.univ → C.BoundedBy Finset.univ B →
        C.ImplementsFullEffort (P.toMultitask m) →
        k1Cost ≤ totalNonAdaptCost (P.toMultitask m) (fun _ => v) C) ∧
      (∃ T : AuditTree m,
        T.Valid (uniformAuditFamily m 2) ∧ T.BoundedPay B ∧
        TreeImplementsFullEffort (P.toMultitask m) T ∧
        totalTreeCost (P.toMultitask m) (fun _ => v) T < k1Cost)) ∧
    (1 ≤ P.p + P.q → lam < P.p * P.q / (2 - P.p - P.q) →
      ∃ C : NonAdaptiveContract m,
        C.Valid (uniformAuditFamily m 2) ∧ C.IsAoN (uniformAuditFamily m 2) ∧
        C.BoundedBy (uniformAuditFamily m 2) B ∧ C.ImplementsFullEffort (P.toMultitask m) ∧
        totalNonAdaptCost (P.toMultitask m) (fun _ => v) C < k1Cost) ∧
    (P.p * P.q / (P.p - P.q) ≤ lam →
      ∀ T : AuditTree m,
        T.Valid Finset.univ → T.BoundedPay B → TreeImplementsFullEffort (P.toMultitask m) T →
        k1Cost ≤ totalTreeCost (P.toMultitask m) (fun _ => v) T)) ∧
  (∀ (P : IdenticalParams) (lam : ℝ), P.Valid → 0 < P.q → P.p < 1 → 0 < lam →
    ∃ K0 : ℕ, ∀ (m k : ℕ), K0 ≤ k → k ≤ m →
      (m : ℝ) * P.c * (P.p + lam) / (P.p - P.q) <
        (m : ℝ) * P.c * (P.p ^ k + lam * (k : ℝ)) / (P.p ^ k - P.q ^ k)) ∧
  ((∃ P : IdenticalParams, P.Valid ∧ IsLowRelParams P) ∧
    ∀ P : IdenticalParams, P.Valid → IsLowRelParams P →
      (∃ C : NonAdaptiveContract 3,
        C.Valid Finset.univ ∧ C.BoundedBy Finset.univ 12 ∧
        C.ImplementsFullEffort (P.toMultitask 3) ∧
        totalNonAdaptCost (P.toMultitask 3) (fun _ => 4 / 3) C < 22 / 3) ∧
      (∃ T : AuditTree 3,
        T.Valid Finset.univ ∧ T.BoundedPay 12 ∧ TreeImplementsFullEffort (P.toMultitask 3) T ∧
        totalTreeCost (P.toMultitask 3) (fun _ => 12 / 5) T < 42 / 5))

/-- **Main Theorem 3:**
    - `(3a)` Division-free Hypergeometric-Binomial `TP_2` (MLRP) and randomized `k`-audit
      threshold optimality for both `Min-Budget` and `Budgeted Min-Pay` (valid including `p = 1`).
    - `(3b)` Guarded exact second-difference identity (`k = 1` linear; `2 ≤ k ≤ m` exact formula)
      and self-contained 2-constraint IC reduction for every `1 ≤ k ≤ m` and `(s, α)`. -/
def MainTheorem3Spec : Prop :=
  -- (3a-i) Division-free Hypergeometric-Binomial TP_2 (MLRP)
  (∀ (m k l₁ l₂ s₁ s₂ : ℕ) (p q : ℝ),
    1 ≤ k → k ≤ m → 0 ≤ q → q ≤ p → p ≤ 1 →
    l₁ < l₂ → l₂ ≤ m → s₁ < s₂ → s₂ ≤ k →
    hyperBinomPMF m k l₁ p q s₂ * hyperBinomPMF m k l₂ p q s₁ ≤
      hyperBinomPMF m k l₁ p q s₁ * hyperBinomPMF m k l₂ p q s₂) ∧
  -- (3a-ii) Randomized k-audit threshold optimality (Min-Budget & Budgeted Min-Pay)
  (∀ (m k : ℕ) (P : IdenticalParams) (B : ℝ) (C : NonAdaptiveContract m),
    P.Valid → 1 ≤ k → k ≤ m → 0 ≤ B →
    C.Valid (uniformAuditFamily m k) → C.BoundedBy (uniformAuditFamily m k) B →
    C.ImplementsFullEffort (P.toMultitask m) →
    ∃ (s : ℕ) (α : ℝ) (C' : NonAdaptiveContract m),
      C'.Valid (uniformAuditFamily m k) ∧
      IsThresholdContract k B s α C' ∧
      C'.BoundedBy (uniformAuditFamily m k) B ∧
      C'.ImplementsFullEffort (P.toMultitask m) ∧
      C'.expectedPay (P.toMultitask m) Finset.univ ≤ C.expectedPay (P.toMultitask m) Finset.univ) ∧
  -- (3b-i) Guarded exact second-difference identity
  (∀ (m l : ℕ) (p q : ℝ), 1 ≤ m → l + 2 ≤ m → 0 ≤ q → q ≤ p → p ≤ 1 →
    hyperBinomTail m 1 (l + 2) p q 1 - 2 * hyperBinomTail m 1 (l + 1) p q 1 +
      hyperBinomTail m 1 l p q 1 = 0) ∧
  (∀ (m k l s : ℕ) (p q : ℝ),
    2 ≤ k → k ≤ m → l + 2 ≤ m → 1 ≤ s → s ≤ k → 0 ≤ q → q ≤ p → p ≤ 1 →
    hyperBinomTail m k (l + 2) p q s - 2 * hyperBinomTail m k (l + 1) p q s +
      hyperBinomTail m k l p q s =
      ((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) * (p - q) ^ 2 *
        ((if 2 ≤ s then hyperBinomPMF (m - 2) (k - 2) l p q (s - 2) else 0) -
         (if s ≤ k - 1 then hyperBinomPMF (m - 2) (k - 2) l p q (s - 1) else 0))) ∧
  -- (3b-ii) Exact 2-constraint reduction for all 1 ≤ k ≤ m and randomized threshold (s, α)
  (∀ (m k s : ℕ) (P : IdenticalParams) (B α : ℝ) (C : NonAdaptiveContract m),
    P.Valid → 1 ≤ k → k ≤ m → 0 ≤ B →
    C.Valid (uniformAuditFamily m k) → IsThresholdContract k B s α C →
    (C.ImplementsFullEffort (P.toMultitask m) ↔
      ((P.toMultitask m).shirkCost ∅ ≤
          C.expectedPay (P.toMultitask m) Finset.univ - C.expectedPay (P.toMultitask m) ∅) ∧
      (∃ i : Fin m, (P.toMultitask m).shirkCost (Finset.univ.erase i) ≤
          C.expectedPay (P.toMultitask m) Finset.univ -
            C.expectedPay (P.toMultitask m) (Finset.univ.erase i))))

/-- **Main Theorem 4:**
    - `(4a)` IC-slack submodularity for every downward-closed `F`, exact `k = 2` `s`-`t` Min-Cut
      identity with nonnegative cut weights, `k = 1` closed form, and explicit `m = 5, k = 2`
      prefix+suffix failure (`154/15 < 34/3`).
    - `(4b)` Exact `HasPartition ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)` NP-hardness reduction
      under heterogeneous integer verification costs (`∑_{i ∈ A} v_i ≤ V`). -/
def MainTheorem4Spec : Prop :=
  -- (4a-i) IC-slack submodularity
  (∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℝ), I.Valid → (∀ A, 0 ≤ w A) →
    ∀ T₁ T₂ : Finset (Fin m),
      icSlack I F w (T₁ ∪ T₂) + icSlack I F w (T₁ ∩ T₂) ≤
        icSlack I F w T₁ + icSlack I F w T₂) ∧
  -- (4a-ii) Exact k = 2 s-t Min-Cut identity & nonnegative edge capacities
  (∀ (m : ℕ) (I : MultitaskInstance m) (w : Finset (Fin m) → ℝ),
    I.Valid → (∀ A, 0 ≤ w A) →
    (∀ i j : Fin m, 0 ≤ minCutEdgeWeight I w i j) ∧
    ∀ T : Finset (Fin m),
      stCutCap I w T =
        icSlack I (uniformAuditFamily m 2) w T +
          ∑ i : Fin m, max (-minCutVertexWeight I w i) 0) ∧
  -- (4a-iii) k = 1 closed form
  (∀ (m : ℕ) (I : MultitaskInstance m), I.Valid → 1 ≤ m →
    (∀ w : Finset (Fin m) → ℝ, MinPayLPFeasible I (uniformAuditFamily m 1) w →
      sepMinPayOpt I ≤ ∑ A ∈ uniformAuditFamily m 1, w A) ∧
    (∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I (uniformAuditFamily m 1) w ∧
      ∑ A ∈ uniformAuditFamily m 1, w A = sepMinPayOpt I)) ∧
  -- (4a-iv) Explicit m = 5, k = 2 prefix+suffix failure (154/15 < 34/3)
  ((∃ I : MultitaskInstance 5, I.Valid ∧ IsNonPrefixInstance I) ∧
    ∀ I : MultitaskInstance 5, I.Valid → IsNonPrefixInstance I →
      (∀ i j : Fin 5, i < j → I.c i / (1 - I.rho i) < I.c j / (1 - I.rho j)) ∧
      (∃ w : Finset (Fin 5) → ℝ,
        (∀ A, 0 ≤ w A) ∧ (∀ A, A ∉ uniformAuditFamily 5 2 → w A = 0) ∧
        ∑ A ∈ uniformAuditFamily 5 2, w A = 154 / 15 ∧
        ∀ S : Finset (Fin 5), IsPrefixOrSuffix5 S →
          0 ≤ icSlack I (uniformAuditFamily 5 2) w (Finset.univ \ S)) ∧
      (∀ T : AuditTree 5,
        T.Valid (uniformAuditFamily 5 2) → T.NonnegPay → TreeImplementsFullEffort I T →
        34 / 3 ≤ T.expectedPay I Finset.univ) ∧
      (∃ w : Finset (Fin 5) → ℝ,
        MinPayLPFeasible I (uniformAuditFamily 5 2) w ∧
        ∑ A ∈ uniformAuditFamily 5 2, w A = 34 / 3)) ∧
  -- (4b) Exact Partition <-> Min-Pay NP-hardness equivalence
  (∀ (n : ℕ) (a : Fin n → ℕ) (H : ℕ),
    2 ≤ H → (∀ i, 1 ≤ a i) → (∑ i, a i = 2 * H) →
    (∃ I : MultitaskInstance n, I.Valid ∧ IsPartitionInstance a H I) ∧
    ∀ I : MultitaskInstance n, I.Valid → IsPartitionInstance a H I →
      (HasPartition a H ↔
        ∃ T : AuditTree n,
          T.Valid (budgetAuditFamily a H) ∧ T.NonnegPay ∧ TreeImplementsFullEffort I T ∧
          T.expectedPay I Finset.univ ≤ (16 * (H : ℝ) ^ 2) / (8 * (H : ℝ) ^ 2 - 1)))

/-! ### 5. Concrete Non-Vacuity Witnesses Across All 4 Main Theorems -/

/-- Concrete rational/integer instances confirming non-vacuity of every model object and
    headline theorem (`δ = 1/100` adaptivity gap, `(1/2, 1/4)` low-reliability reversal,
    `m = 4, k = 2` Hypergeometric-Binomial strict `TP_2`, `m = 5, k = 2` non-prefix gap,
    and `Partition` YES `[1, 2, 3]` / NO `[2, 4, 8]` witnesses). -/
def NonVacuitySpec : Prop :=
  -- (NV1) Concrete δ = 1/100 adaptivity gap (B_ad ≤ 75/74, B_na ≥ 150/101, ratio ≥ 148/101)
  (∃ I : MultitaskInstance 3, I.Valid ∧ IsAdaptGapInstance (1 / 100) I ∧
    (∃ T : AuditTree 3,
      T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (75 / 74) ∧ TreeImplementsFullEffort I T) ∧
    (∀ (B : ℝ) (C : NonAdaptiveContract 3),
      C.Valid (uniformAuditFamily 3 2) → C.BoundedBy (uniformAuditFamily 3 2) B →
      C.ImplementsFullEffort I → (150 / 101 : ℝ) ≤ B)) ∧
  -- (NV2) Concrete low-reliability reversal witnesses at (p, q) = (1/2, 1/4), B = 12
  (∃ P : IdenticalParams, P.Valid ∧ IsLowRelParams P ∧
    (∃ C : NonAdaptiveContract 3,
      C.Valid Finset.univ ∧ C.BoundedBy Finset.univ 12 ∧
      C.ImplementsFullEffort (P.toMultitask 3) ∧
      totalNonAdaptCost (P.toMultitask 3) (fun _ => 4 / 3) C ≤ 80 / 11) ∧
    (∃ T : AuditTree 3,
      T.Valid Finset.univ ∧ T.BoundedPay 12 ∧ TreeImplementsFullEffort (P.toMultitask 3) T ∧
      totalTreeCost (P.toMultitask 3) (fun _ => 12 / 5) T ≤ 696 / 85)) ∧
  -- (NV3) Concrete Hypergeometric-Binomial PMF normalization & strict TP_2 at m = 4, k = 2
  (∑ s ∈ Finset.range 3, hyperBinomPMF 4 2 2 (1 / 2) (1 / 5) s = 1 ∧
    hyperBinomPMF 4 2 1 (1 / 2) (1 / 5) 2 * hyperBinomPMF 4 2 3 (1 / 2) (1 / 5) 0 <
      hyperBinomPMF 4 2 1 (1 / 2) (1 / 5) 0 * hyperBinomPMF 4 2 3 (1 / 2) (1 / 5) 2) ∧
  -- (NV4) Concrete m = 5, k = 2 non-prefix strict gap (154/15 < 34/3)
  (∃ I : MultitaskInstance 5, I.Valid ∧ IsNonPrefixInstance I ∧
    (154 / 15 : ℝ) < 34 / 3 ∧
    (∀ T : AuditTree 5,
      T.Valid (uniformAuditFamily 5 2) → T.NonnegPay → TreeImplementsFullEffort I T →
      34 / 3 ≤ T.expectedPay I Finset.univ)) ∧
  -- (NV5) Concrete Partition YES [1, 2, 3] (H = 3, τ = 144/71) and NO [2, 4, 8] (H = 7, τ = 784/391)
  (let aYes : Fin 3 → ℕ := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3
   let aNo  : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 4 | _ => 8
   HasPartition aYes 3 ∧
   (∃ I : MultitaskInstance 3, I.Valid ∧ IsPartitionInstance aYes 3 I ∧
     ∃ T : AuditTree 3,
       T.Valid (budgetAuditFamily aYes 3) ∧ T.NonnegPay ∧ TreeImplementsFullEffort I T ∧
       T.expectedPay I Finset.univ ≤ 144 / 71) ∧
   ¬ HasPartition aNo 7 ∧
   (∃ I : MultitaskInstance 3, I.Valid ∧ IsPartitionInstance aNo 7 I ∧
     ∀ T : AuditTree 3,
       T.Valid (budgetAuditFamily aNo 7) → T.NonnegPay → TreeImplementsFullEffort I T →
       (784 / 391 : ℝ) < T.expectedPay I Finset.univ))

/-! ### 6. Master Conjunction (Proved Verbatim in `AuditedMultitask/Master.lean`) -/

/-- Master conjunction of all six verified AMC-VB specifications (baseline `FoundationSpec`,
    the 4 standalone headline theorems `MainTheorem1Spec`–`MainTheorem4Spec`, and
    concrete `NonVacuitySpec`). -/
def AuditedMultitaskMasterSpec : Prop :=
  FoundationSpec ∧
  MainTheorem1Spec ∧
  MainTheorem2Spec ∧
  MainTheorem3Spec ∧
  MainTheorem4Spec ∧
  NonVacuitySpec

end AuditedMultitask

end
