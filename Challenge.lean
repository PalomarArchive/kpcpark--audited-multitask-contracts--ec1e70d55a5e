module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.W.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: Audited Multitask Contracts under Verification Bottlenecks (`AMC-VB`)

Self-contained, Mathlib-only specification of the 11 selected headline theorems developed in
*Audited Multitask Contracts under Verification Bottlenecks: Phase Transitions, Adaptivity
Separations, and Complexity Dichotomies* (Yoon-Jong Lee, 2026; archival release
`doi:10.5281/zenodo.25028337`), extending Dütting et al. (`arXiv:2109.14260v2`),
Saig et al. (`arXiv:2603.17212v2`), and Saig–Talgam-Cohen–Tolkowsky (`arXiv:2612.06008v1`):

1. **Adaptivity Collapse vs. Finite-`B` Separation, Budget–Verification Uncertainty, Full-Effort
   Cost Attainment, and 3-Regime Anti-Bundling Phase Bounds (8 Declarations):**
   `mainTheorem1a`, `mainTheorem1c_adaptivity_gap`, `uncertainty_principle`,
   `finite_budget_equilibrium_attainment`, `adaptive_k1_optimal_of_bellman`,
   `regime2_nonAdapt_lower`, `regime2_adaptive_strict_witness`, and
   `regime3_nonAdapt_strict_witness`.
2. **Arbitrary-`k` Hypergeometric-Binomial `TP_2`, Randomized Threshold Optimality, and Exact
   2-Constraint IC Reduction (3 Declarations):**
   `hyperBinomPMF_tp2`, `threshold_optimality_3a`, and `two_constraint_reduction_3b`.

Scope & priority note: This `Challenge.lean` isolates 11 selected theorems developed in the
accompanying work under 300 lines for direct human audit; no exhaustive search of the wider
literature outside the three cited anchors was performed, so novelty/priority relative to the
broader literature is unknown. Classical baselines (`FoundationSpec`: `k = m` A3 / Laux 2001
recovery, separable optima, Mitten 1960) and companion results (`PoSep = k`, Russo–Abel/TV
barriers, IC-slack submodularity, `k = 2` Min-Cut, `Partition` NP-hardness, `NV1–NV5`) remain
in `AuditedMultitask/` outside `comparator.json`.
-/

@[expose] public section

namespace AuditedMultitask
open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Multitask Instance, Audit Families & Adaptive/Non-Adaptive Contracts -/

/-- Pure-data `m`-task binary-effort, binary-outcome multitask instance (`c_i > 0`, `0 ≤ q_i < p_i ≤ 1`). -/
structure MultitaskInstance (m : ℕ) where (c : Fin m → ℝ) (p : Fin m → ℝ) (q : Fin m → ℝ)
def MultitaskInstance.Valid {m : ℕ} (I : MultitaskInstance m) : Prop :=
  (∀ i, 0 < I.c i) ∧ (∀ i, 0 ≤ I.q i) ∧ (∀ i, I.q i < I.p i) ∧ (∀ i, I.p i ≤ 1)

/-- Pure-data identical-task parameters `(c, p, q)` and lift to `m` tasks. -/
structure IdenticalParams where (c : ℝ) (p : ℝ) (q : ℝ)
def IdenticalParams.Valid (P : IdenticalParams) : Prop := 0 < P.c ∧ 0 ≤ P.q ∧ P.q < P.p ∧ P.p ≤ 1
def IdenticalParams.toMultitask (P : IdenticalParams) (m : ℕ) : MultitaskInstance m where
  c := fun _ => P.c; p := fun _ => P.p; q := fun _ => P.q

/-- Likelihood ratio `ρ_i = q_i / p_i`, shirk cost `c(K \ S)`, task success probability, and observation probability. -/
noncomputable def MultitaskInstance.rho {m : ℕ} (I : MultitaskInstance m) (i : Fin m) : ℝ := I.q i / I.p i
def MultitaskInstance.shirkCost {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) : ℝ := ∑ i ∈ Finset.univ \ S, I.c i
def MultitaskInstance.succProb {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ S then I.p i else I.q i
def MultitaskInstance.obsProb {m : ℕ} (I : MultitaskInstance m) (S A Y : Finset (Fin m)) : ℝ :=
  ∏ i ∈ A, (if i ∈ Y then I.succProb S i else 1 - I.succProb S i)

/-- Downward-closed nonempty audit family `F ⊆ 2^K` and uniform capacity family `F_k = {A : |A| ≤ k}`. -/
def IsDownwardClosed {m : ℕ} (F : Finset (Finset (Fin m))) : Prop := F.Nonempty ∧ ∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F
def uniformAuditFamily (m k : ℕ) : Finset (Finset (Fin m)) := Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ k)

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

/-- Randomized adaptive audit decision tree (`WType (@AuditArity m)`). -/
abbrev AuditTree (m : ℕ) : Type := WType (@AuditArity m)

/-- Distinct-task & family-feasibility path invariant from already-visited set `visited`. -/
def AuditTree.ValidAt {m : ℕ} (F : Finset (Finset (Fin m))) : Finset (Fin m) → AuditTree m → Prop
  | _, ⟨.leaf _, _⟩ => True
  | visited, ⟨.query i, ch⟩ =>
      i ∉ visited ∧ insert i visited ∈ F ∧
      AuditTree.ValidAt F (insert i visited) (ch true) ∧ AuditTree.ValidAt F (insert i visited) (ch false)
  | visited, ⟨.chance _ w, ch⟩ => (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ ∀ j, AuditTree.ValidAt F visited (ch j)

/-- Root validity `AuditTree.Valid F T`: static distinct-task path invariant starting from `∅`. -/
def AuditTree.Valid {m : ℕ} (F : Finset (Finset (Fin m))) (T : AuditTree m) : Prop := T.ValidAt F ∅

/-- Expected transfer paid by adaptive tree `T` under agent effort subset `S ⊆ K`. -/
def AuditTree.expectedPay {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) : AuditTree m → ℝ
  | ⟨.leaf pay, _⟩ => pay
  | ⟨.query i, ch⟩ => I.succProb S i * expectedPay I S (ch true) + (1 - I.succProb S i) * expectedPay I S (ch false)
  | ⟨.chance _ w, ch⟩ => ∑ j, w j * expectedPay I S (ch j)

/-- Expected additive verification cost incurred by adaptive tree `T` under effort `S`. -/
def AuditTree.expectedAuditCost {m : ℕ} (I : MultitaskInstance m) (v : Fin m → ℝ) (S : Finset (Fin m)) : AuditTree m → ℝ
  | ⟨.leaf _, _⟩ => 0
  | ⟨.query i, ch⟩ =>
      v i + I.succProb S i * expectedAuditCost I v S (ch true) + (1 - I.succProb S i) * expectedAuditCost I v S (ch false)
  | ⟨.chance _ w, ch⟩ => ∑ j, w j * expectedAuditCost I v S (ch j)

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

/-- Incentive compatibility for full effort `K`: `c(K) - c(S) ≤ E_K[t] - E_S[t]` for all `S ⊆ K`. -/
def TreeImplementsFullEffort {m : ℕ} (I : MultitaskInstance m) (T : AuditTree m) : Prop :=
  ∀ S : Finset (Fin m), I.shirkCost S ≤ T.expectedPay I Finset.univ - T.expectedPay I S

/-- Total principal cost under full effort `K`: expected transfer plus expected verification cost. -/
def totalTreeCost {m : ℕ} (I : MultitaskInstance m) (v : Fin m → ℝ) (T : AuditTree m) : ℝ :=
  T.expectedPay I Finset.univ + T.expectedAuditCost I v Finset.univ

/-- Pure-data non-adaptive randomized audited contract `(μ, t)` and its validity, costs, cap, AoN, and IC predicates. -/
structure NonAdaptiveContract (m : ℕ) where (μ : Finset (Fin m) → ℝ) (t : Finset (Fin m) → Finset (Fin m) → ℝ)
def NonAdaptiveContract.Valid {m : ℕ} (F : Finset (Finset (Fin m))) (C : NonAdaptiveContract m) : Prop :=
  (∀ A, 0 ≤ C.μ A) ∧ (∀ A, A ∉ F → C.μ A = 0) ∧ (∑ A ∈ F, C.μ A = 1) ∧ (∀ A ∈ F, ∀ Y ∈ A.powerset, 0 ≤ C.t A Y)
def NonAdaptiveContract.expectedPay {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m)) (C : NonAdaptiveContract m) : ℝ :=
  ∑ A : Finset (Fin m), C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y
def NonAdaptiveContract.expectedAuditCost {m : ℕ} (v : Fin m → ℝ) (C : NonAdaptiveContract m) : ℝ :=
  ∑ A : Finset (Fin m), C.μ A * ∑ i ∈ A, v i
def NonAdaptiveContract.BoundedBy {m : ℕ} (F : Finset (Finset (Fin m))) (B : ℝ) (C : NonAdaptiveContract m) : Prop :=
  ∀ A ∈ F, ∀ Y ∈ A.powerset, C.t A Y ≤ B
def NonAdaptiveContract.IsAoN {m : ℕ} (F : Finset (Finset (Fin m))) (C : NonAdaptiveContract m) : Prop :=
  ∀ A ∈ F, ∀ Y ∈ A.powerset, Y ≠ A → C.t A Y = 0
def NonAdaptiveContract.ImplementsFullEffort {m : ℕ} (I : MultitaskInstance m) (C : NonAdaptiveContract m) : Prop :=
  ∀ S : Finset (Fin m), I.shirkCost S ≤ C.expectedPay I Finset.univ - C.expectedPay I S
def totalNonAdaptCost {m : ℕ} (I : MultitaskInstance m) (v : Fin m → ℝ) (C : NonAdaptiveContract m) : ℝ :=
  C.expectedPay I Finset.univ + C.expectedAuditCost v

/-- Exact `Min-Pay` LP feasibility (`LP_MinPay(F)`). -/
def MinPayLPFeasible {m : ℕ} (I : MultitaskInstance m) (F : Finset (Finset (Fin m))) (w : Finset (Fin m) → ℝ) : Prop :=
  (∀ A, 0 ≤ w A) ∧ (∀ A, A ∉ F → w A = 0) ∧
  ∀ S : Finset (Fin m), I.shirkCost S ≤ ∑ A ∈ F, w A * (1 - ∏ i ∈ A \ S, I.rho i)

/-- Exact Binomial PMF `b_{n, p}(j) = C(n, j) p^j (1 - p)^{n - j}` and TV distance (ordered before `IsAdaptGapInstance` to align `Nat.AtLeastTwo 2` proof abstraction with `Statement.lean`). -/
def binomPMF (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)
noncomputable def binomTV (k : ℕ) (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1), |binomPMF k p j - binomPMF k q j|

/-- Predicate identifying the 3-task rational adaptivity-gap family `I(δ)` (`0 < δ < 1/8`). -/
def IsAdaptGapInstance (δ : ℝ) (I : MultitaskInstance 3) : Prop :=
  I.c 0 = δ ∧ I.p 0 = 1 / 2 ∧ I.q 0 = 1 / 2 - δ ∧ I.c 1 = δ / 2 ∧ I.p 1 = 1 ∧ I.q 1 = 1 - δ ∧
  I.c 2 = δ / 2 ∧ I.p 2 = δ ∧ I.q 2 = 0

/-! ### 2. Hypergeometric-Binomial Distribution & Randomized Threshold Contracts -/

/-- Exact Binomial convolution PMF of `Bin(j, p) * Bin(r, q)` at `s`. -/
def binomConvPMF (j r : ℕ) (p q : ℝ) (s : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (s + 1), binomPMF j p x * binomPMF r q (s - x)

/-- Hypergeometric-Binomial PMF `P^{(m, k)}_ell(N_A = s)` under uniform `k`-auditing of `m` identical tasks. -/
noncomputable def hyperBinomPMF (m k ell : ℕ) (p q : ℝ) (s : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1),
    ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) * binomConvPMF j (k - j) p q s) / (Nat.choose m k : ℝ)

/-- Randomized `k`-audit threshold contract `(s, α)` at budget `B`. -/
def IsThresholdContract {m : ℕ} (k : ℕ) (B : ℝ) (s : ℕ) (α : ℝ) (C : NonAdaptiveContract m) : Prop :=
  s ≤ k ∧ 0 ≤ α ∧ α ≤ 1 ∧
  (∀ A, C.μ A = if A.card = k then (1 : ℝ) / (Nat.choose m k : ℝ) else 0) ∧
  (∀ A ∈ uniformAuditFamily m k, A.card = k → ∀ Y ∈ A.powerset,
    C.t A Y = if s < Y.card then B else if Y.card = s then α * B else 0)

/-! ### 3. Compared Purely Original Headline Theorems (11 Declarations) -/

/-- Universal `B = ∞` adaptive-to-non-adaptive `Min-Pay` collapse to `LP_MinPay(F)` and AoN contracts. -/
theorem mainTheorem1a {m : ℕ} (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (hI : I.Valid) (hF : IsDownwardClosed F) :
    (∀ T : AuditTree m, T.Valid F → T.NonnegPay → TreeImplementsFullEffort I T →
      ∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w ∧ ∑ A ∈ F, w A = T.expectedPay I Finset.univ) ∧
    (∀ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w →
      ∃ C : NonAdaptiveContract m, C.Valid F ∧ C.IsAoN F ∧ C.ImplementsFullEffort I ∧
        C.expectedPay I Finset.univ = ∑ A ∈ F, w A) := by sorry

/-- Strict finite-`B` adaptivity separation (`m = 3, k = 2`, `B_ad ≤ 3/(3 - 4δ)` vs `B_na ≥ 3/(2(1 + δ))`, ratio `→ 3/2`). -/
theorem mainTheorem1c_adaptivity_gap :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
      (∃ I : MultitaskInstance 3, I.Valid ∧ IsAdaptGapInstance δ I) ∧
      ∀ I : MultitaskInstance 3, I.Valid → IsAdaptGapInstance δ I →
        (∃ T : AuditTree 3, T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (3 / (3 - 4 * δ)) ∧ TreeImplementsFullEffort I T) ∧
        (∀ (B : ℝ) (C : NonAdaptiveContract 3), C.Valid (uniformAuditFamily 3 2) →
          C.BoundedBy (uniformAuditFamily 3 2) B → C.ImplementsFullEffort I → 3 / (2 * (1 + δ)) ≤ B) := by sorry

/-- Universal Budget–Verification Uncertainty Principle over all valid, `B`-bounded, full-effort-IC randomized adaptive trees `T`. -/
theorem uncertainty_principle {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (v : Fin m → ℝ) (B : ℝ) (T : AuditTree m)
    (hI : I.Valid) (hv : ∀ i, 0 ≤ v i) (_hB : 0 ≤ B)
    (hTv : T.Valid F) (hTb : T.BoundedPay B) (hTic : TreeImplementsFullEffort I T) :
    ∑ i : Fin m, v i * I.c i / (I.p i - I.q i) ≤ B * T.expectedAuditCost I v Finset.univ := by sorry

/-- Attainment of the minimum full-effort total cost (`totalTreeCost I v`) over all valid, `B`-bounded, full-effort-IC randomized adaptive trees under any feasible finite transfer cap `B > 0`. -/
theorem finite_budget_equilibrium_attainment {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (v : Fin m → ℝ) (B : ℝ)
    (_hI : I.Valid) (_hF : IsDownwardClosed F) (hB : 0 < B) (_hv : ∀ i, 0 ≤ v i)
    (hfeas : ∃ T : AuditTree m, T.Valid F ∧ T.BoundedPay B ∧ TreeImplementsFullEffort I T) :
    ∃ Tstar : AuditTree m, Tstar.Valid F ∧ Tstar.BoundedPay B ∧ TreeImplementsFullEffort I Tstar ∧
      ∀ T : AuditTree m, T.Valid F → T.BoundedPay B → TreeImplementsFullEffort I T →
        totalTreeCost I v Tstar ≤ totalTreeCost I v T := by sorry

/-- Regime I (`p < 1, v > 0, p + q ≥ 1, λ ≥ pq/(1 - q)`) and unconditional (`λ ≥ pq/(p - q)`) lower bound matching the `k = 1` benchmark cost over all valid `B`-bounded full-effort-IC adaptive trees (`∀ B > 0`). -/
theorem adaptive_k1_optimal_of_bellman {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hp1 : P.p < 1) (hv : 0 < v) (hB : 0 < B)
    (hreg : (1 ≤ P.p + P.q ∧ P.p * P.q / (1 - P.q) ≤ v / B) ∨ P.p * P.q / (P.p - P.q) ≤ v / B)
    (T : AuditTree m) (hTv : T.Valid Finset.univ) (hTb : T.BoundedPay B)
    (hTic : TreeImplementsFullEffort (P.toMultitask m) T) :
    (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) ≤ totalTreeCost (P.toMultitask m) (fun _ => v) T := by sorry

/-- Regime II (`0 < q < p < 1, v > 0, p + q ≥ 1, pq/(2 - p - q) ≤ λ`) lower bound matching the `k = 1` benchmark cost over all valid `B`-bounded full-effort-IC non-adaptive contracts (`∀ B > 0`). -/
theorem regime2_nonAdapt_lower {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hv : 0 < v) (hB : 0 < B)
    (hpq1 : 1 ≤ P.p + P.q) (hlam : P.p * P.q / (2 - P.p - P.q) ≤ v / B)
    (C : NonAdaptiveContract m) (hCv : C.Valid Finset.univ)
    (hCb : C.BoundedBy Finset.univ B) (hCic : C.ImplementsFullEffort (P.toMultitask m)) :
    (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) ≤ totalNonAdaptCost (P.toMultitask m) (fun _ => v) C := by sorry

/-- Regime II (`m ≥ 2, 0 < q < p < 1, v > 0, B ≥ mc/(p - q), p + q ≥ 1, λ < pq/(1 - q)`) strict adaptive `k = 2` witness beating `k1Cost` (proved via a fail-fast tree construction in `AuditedMultitask.PhaseMain`). -/
theorem regime2_adaptive_strict_witness {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hm2 : 2 ≤ m) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hv : 0 < v)
    (hB_lb : (m : ℝ) * P.c / (P.p - P.q) ≤ B) (hpq1 : 1 ≤ P.p + P.q) (hlam_lt : v / B < P.p * P.q / (1 - P.q)) :
    ∃ T : AuditTree m, T.Valid (uniformAuditFamily m 2) ∧ T.BoundedPay B ∧
      TreeImplementsFullEffort (P.toMultitask m) T ∧
      totalTreeCost (P.toMultitask m) (fun _ => v) T < (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) := by sorry

/-- Regime III (`m ≥ 2, 0 < q < p < 1, v > 0, B ≥ mc/(p - q), p + q ≥ 1, λ < pq/(2 - p - q)`) strict non-adaptive `k = 2` AoN witness beating `k1Cost`. -/
theorem regime3_nonAdapt_strict_witness {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hm2 : 2 ≤ m) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hv : 0 < v)
    (hB_lb : (m : ℝ) * P.c / (P.p - P.q) ≤ B) (hpq1 : 1 ≤ P.p + P.q) (hlam_lt : v / B < P.p * P.q / (2 - P.p - P.q)) :
    ∃ C : NonAdaptiveContract m, C.Valid (uniformAuditFamily m 2) ∧ C.IsAoN (uniformAuditFamily m 2) ∧
      C.BoundedBy (uniformAuditFamily m 2) B ∧ C.ImplementsFullEffort (P.toMultitask m) ∧
      totalNonAdaptCost (P.toMultitask m) (fun _ => v) C < (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) := by sorry

/-- Division-free Hypergeometric-Binomial `TP_2` (MLRP) via `PF_2` and Cauchy–Binet for all `0 ≤ k ≤ m`. -/
theorem hyperBinomPMF_tp2 {m k l₁ l₂ s₁ s₂ : ℕ} {p q : ℝ}
    (hkm : k ≤ m) (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hl : l₁ ≤ l₂) (hl₂ : l₂ ≤ m) (hs : s₁ ≤ s₂) :
    hyperBinomPMF m k l₁ p q s₂ * hyperBinomPMF m k l₂ p q s₁ ≤
      hyperBinomPMF m k l₁ p q s₁ * hyperBinomPMF m k l₂ p q s₂ := by sorry

/-- Universal randomized `k`-audit threshold `(s, α)` optimality for `Min-Budget` and `Budgeted Min-Pay` (including `p = 1`). -/
theorem threshold_optimality_3a {m k : ℕ} {P : IdenticalParams} {B : ℝ}
    {C : NonAdaptiveContract m} (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hB0 : 0 ≤ B)
    (hCvalid : C.Valid (uniformAuditFamily m k)) (hCbdd : C.BoundedBy (uniformAuditFamily m k) B)
    (hCIC : C.ImplementsFullEffort (P.toMultitask m)) :
    ∃ (s : ℕ) (α : ℝ) (C' : NonAdaptiveContract m),
      C'.Valid (uniformAuditFamily m k) ∧ IsThresholdContract k B s α C' ∧
      C'.BoundedBy (uniformAuditFamily m k) B ∧ C'.ImplementsFullEffort (P.toMultitask m) ∧
      C'.expectedPay (P.toMultitask m) Finset.univ ≤ C.expectedPay (P.toMultitask m) Finset.univ := by sorry

/-- Exact 2-constraint IC reduction (`S = ∅` and single-shirk `S = K \ {i}`) for all `1 ≤ k ≤ m` and randomized thresholds `(s, α)`. -/
theorem two_constraint_reduction_3b {m k s : ℕ} {P : IdenticalParams} {B α : ℝ}
    {C : NonAdaptiveContract m} (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hB0 : 0 ≤ B)
    (_hCvalid : C.Valid (uniformAuditFamily m k)) (hT : IsThresholdContract k B s α C) :
    C.ImplementsFullEffort (P.toMultitask m) ↔
      ((P.toMultitask m).shirkCost ∅ ≤ C.expectedPay (P.toMultitask m) Finset.univ - C.expectedPay (P.toMultitask m) ∅) ∧
      (∃ i : Fin m, (P.toMultitask m).shirkCost (Finset.univ.erase i) ≤
        C.expectedPay (P.toMultitask m) Finset.univ - C.expectedPay (P.toMultitask m) (Finset.univ.erase i)) := by sorry

end AuditedMultitask

end
