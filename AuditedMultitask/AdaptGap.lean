module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 3: Finite-Budget Adaptivity Separation (`m = 3, k = 2`, Ratio `→ 3/2`)

Proves `MainTheorem1Spec (1c)` adaptivity separation and `NonVacuitySpec (NV1)`:
- Existence and validity of the 3-task rational family `I(δ)` for all `0 < δ < 1/8`.
- Explicit deterministic depth-2 adaptive tree satisfying all 8 IC constraints with
  per-outcome budget cap `B_ad(δ) = 3 / (3 - 4 δ)`.
- Exact 3-line single-shirk Farkas dual `y = (1/2, 1, 1)` over all 7 subsets `A ∈ F_2`
  (`∅`, singletons, and pairs) proving every non-adaptive `k = 2` contract requires
  `B_na(δ) ≥ 3 / (2 (1 + δ))`, giving ratio `≥ (3 - 4 δ) / (2 (1 + δ)) → 3/2`.
- Concrete rational specialization at `δ = 1/100`: `B_ad ≤ 75/74`, `B_na ≥ 150/101`
  (exact ratio `≥ 148/101 > 1.465`).
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Explicit 3-Task Family `I(δ)` and Depth-2 Adaptive Tree -/

/-- Explicit 3-task rational adaptivity-gap family `I(δ)`. -/
noncomputable def adaptGapInst (δ : ℝ) : MultitaskInstance 3 where
  c := fun i => match i.val with | 0 => δ | 1 => δ / 2 | _ => δ / 2
  p := fun i => match i.val with | 0 => 1 / 2 | 1 => 1 | _ => δ
  q := fun i => match i.val with | 0 => 1 / 2 - δ | 1 => 1 - δ | _ => 0

lemma adaptGapInst_valid {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) :
    (adaptGapInst δ).Valid ∧ IsAdaptGapInstance δ (adaptGapInst δ) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [adaptGapInst] <;> linarith
  · intro i; fin_cases i <;> simp [adaptGapInst] <;> linarith
  · intro i; fin_cases i <;> simp [adaptGapInst] <;> linarith
  · intro i; fin_cases i <;> simp [adaptGapInst] <;> linarith
  · simp [IsAdaptGapInstance, adaptGapInst]

/-- Deterministic depth-2 adaptive audit tree for `I(δ)`:
    query task `0`; if `Y_0 = 1`, query task `1` and pay `B` iff `Y_1 = 1`;
    if `Y_0 = 0`, query task `2` and pay `B` iff `Y_2 = 1`. -/
def adaptGapTree (B : ℝ) : AuditTree 3 :=
  AuditTree.query (0 : Fin 3)
    (AuditTree.query (1 : Fin 3) (AuditTree.leaf B) (AuditTree.leaf 0))
    (AuditTree.query (2 : Fin 3) (AuditTree.leaf B) (AuditTree.leaf 0))

lemma adaptGapTree_valid (B : ℝ) :
    (adaptGapTree B).Valid (uniformAuditFamily 3 2) := by
  simp only [adaptGapTree, AuditTree.Valid, AuditTree.query, AuditTree.leaf,
    AuditTree.ValidAt, Bool.cond_true, Bool.cond_false]
  refine ⟨by simp, ?_, ⟨?_, ?_, trivial, trivial⟩, ⟨?_, ?_, trivial, trivial⟩⟩
  · simp [uniformAuditFamily]
  · simp
  · simp [uniformAuditFamily]
  · simp
  · simp [uniformAuditFamily]

lemma adaptGapTree_boundedPay {B : ℝ} (hB : 0 ≤ B) :
    (adaptGapTree B).BoundedPay B := by
  simp [adaptGapTree, AuditTree.query, AuditTree.leaf, AuditTree.BoundedPay, hB]

lemma adaptGapTree_expectedPay (I : MultitaskInstance 3) (S : Finset (Fin 3)) (B : ℝ) :
    (adaptGapTree B).expectedPay I S =
      B * (I.succProb S 0 * I.succProb S 1 + (1 - I.succProb S 0) * I.succProb S 2) := by
  simp only [adaptGapTree, AuditTree.query, AuditTree.leaf, AuditTree.expectedPay,
    Bool.cond_true, Bool.cond_false]
  ring

/-- Adaptive upper bound `B_ad(δ) ≤ 3 / (3 - 4 δ)` across all 8 effort subsets `S ⊆ Fin 3`. -/
theorem adaptGap_tree_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {I : MultitaskInstance 3} (hIg : IsAdaptGapInstance δ I) :
    ∃ T : AuditTree 3,
      T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (3 / (3 - 4 * δ)) ∧
      TreeImplementsFullEffort I T := by
  rcases hIg with ⟨hc0, hp0, hq0, hc1, hp1, hq1, hc2, hp2, hq2⟩
  have hden_pos : 0 < 3 - 4 * δ := by linarith
  let B : ℝ := 3 / (3 - 4 * δ)
  have hB_pos : 0 < B := div_pos (by norm_num) hden_pos
  refine ⟨adaptGapTree B, adaptGapTree_valid B, adaptGapTree_boundedPay (le_of_lt hB_pos), ?_⟩
  intro S
  rw [adaptGapTree_expectedPay I Finset.univ B, adaptGapTree_expectedPay I S B]
  have hshirk : I.shirkCost S =
      (if (0 : Fin 3) ∈ S then 0 else I.c 0) +
      (if (1 : Fin 3) ∈ S then 0 else I.c 1) +
      (if (2 : Fin 3) ∈ S then 0 else I.c 2) := by
    unfold MultitaskInstance.shirkCost
    have hfil : Finset.univ \ S = Finset.univ.filter (fun i : Fin 3 => i ∉ S) := by ext x; simp
    rw [hfil, Finset.sum_filter, Fin.sum_univ_three]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]
  rw [hshirk]
  have hBmul : ∀ x y : ℝ, y * (3 - 4 * δ) ≤ 3 * x → y ≤ B * x := by
    intro x y hxy
    simp only [B]
    have h1 : y ≤ 3 * x / (3 - 4 * δ) := (le_div_iff₀ hden_pos).mpr hxy
    linarith [show 3 / (3 - 4 * δ) * x = 3 * x / (3 - 4 * δ) by ring]
  rw [← mul_sub]
  refine hBmul _ _ ?_
  have hfull : I.succProb Finset.univ 0 * I.succProb Finset.univ 1 +
      (1 - I.succProb Finset.univ 0) * I.succProb Finset.univ 2 = (1 + δ) / 2 := by
    simp only [MultitaskInstance.succProb, Finset.mem_univ, ↓reduceIte, hp0, hp1, hp2]
    ring
  rw [hfull]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    simp only [h0, h1, h2, ↓reduceIte, MultitaskInstance.succProb,
      hc0, hp0, hq0, hc1, hp1, hq1, hc2, hp2, hq2] <;>
    nlinarith

/-! ### 2. Exact 3-Line Single-Shirk Farkas Dual Lower Bound (`B_na ≥ 3 / (2 (1 + δ))`) -/

private lemma fin3_card_le_two_cases (A : Finset (Fin 3)) (hA : A.card ≤ 2) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
    by_cases h2 : (2 : Fin 3) ∈ A
  · exfalso
    have huniv : A = Finset.univ := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hA
    omega
  · right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; right
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · left
    ext x; fin_cases x <;> simp [h0, h1, h2]

private lemma sum_powerset_singleton {α : Type*} [DecidableEq α] (a : α) (f : Finset α → ℝ) :
    ∑ Y ∈ ({a} : Finset α).powerset, f Y = f ∅ + f {a} := by
  have hp : ({a} : Finset α).powerset = {∅, {a}} := by
    ext Y
    simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  have hne : (∅ : Finset α) ≠ {a} := (Finset.singleton_ne_empty a).symm
  rw [hp, Finset.sum_pair hne]

private lemma sum_powerset_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : Finset α → ℝ) :
    ∑ Y ∈ ({a, b} : Finset α).powerset, f Y = f ∅ + f {a} + f {b} + f {a, b} := by
  have hp : ({a, b} : Finset α).powerset = {∅, {a}, {b}, {a, b}} := by
    ext Y
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hY
      by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y
      · right; right; right
        ext x; exact ⟨fun hx => hY hx, fun hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption⟩
      · right; left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have := hY hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hb
        · rintro rfl; exact ha
      · right; right; left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have := hY hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hx ha
          · rfl
        · rintro rfl; exact hb
      · left
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := hY hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl)
      · exact Finset.empty_subset _
      · intro x hx; simp [Finset.mem_singleton.mp hx]
      · intro x hx; simp [Finset.mem_singleton.mp hx]
      · exact Finset.Subset.refl _
  rw [hp]
  have h1 : (∅ : Finset α) ∉ ({ {a}, {b}, {a, b} } : Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty a).symm, (Finset.singleton_ne_empty b).symm,
      (Finset.insert_ne_empty a {b}).symm⟩
  have h2 : ({a} : Finset α) ∉ ({ {b}, {a, b} } : Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h; exact hab (Finset.singleton_injective h)
    · intro h
      have : b ∈ ({a} : Finset α) := h ▸ by simp
      exact hab (Finset.mem_singleton.mp this).symm
  have h3 : ({b} : Finset α) ∉ ({ {a, b} } : Finset (Finset α)) := by
    simp only [Finset.mem_singleton]
    intro h
    have : a ∈ ({b} : Finset α) := h ▸ by simp
    exact hab (Finset.mem_singleton.mp this)
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

private lemma adaptGap_dual_coeff_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {I : MultitaskInstance 3} (hIg : IsAdaptGapInstance δ I)
    (A : Finset (Fin 3)) (hA : A ∈ uniformAuditFamily 3 2)
    (t : Finset (Fin 3) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ Y ∈ A.powerset, 0 ≤ t Y ∧ t Y ≤ B) :
    ∑ Y ∈ A.powerset,
      t Y * ((1 / 2 : ℝ) * (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 0) A Y) +
             (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 1) A Y) +
             (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 2) A Y)) ≤
    B * (δ * (1 + δ)) := by
  rcases hIg with ⟨_, hp0, hq0, _, hp1, hq1, _, hp2, hq2⟩
  have hcard : A.card ≤ 2 := (Finset.mem_filter.mp hA).2
  have hcases := fin3_card_le_two_cases A hcard
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hδsq : 0 < δ * δ := mul_pos hδ0 hδ0
  have hBδ : 0 ≤ B * δ := mul_nonneg hB (le_of_lt hδ0)
  have hBδ2 : 0 ≤ B * (δ * δ) := mul_nonneg hB (le_of_lt hδsq)
  have hneg : ∀ x c : ℝ, 0 ≤ x → c ≤ 0 → x * c ≤ 0 :=
    fun x c hx hc => mul_nonpos_of_nonneg_of_nonpos hx hc
  have hpos : ∀ x c : ℝ, x ≤ B → 0 ≤ c → x * c ≤ B * c :=
    fun x c hx hc => mul_le_mul_of_nonneg_right hx hc
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- A = ∅
    simp only [Finset.powerset_empty, Finset.sum_singleton, MultitaskInstance.obsProb,
      Finset.prod_empty, sub_self, mul_zero, add_zero]
    linarith
  · -- A = {0}
    rw [sum_powerset_singleton]
    have h0 := ht ∅ (Finset.empty_mem_powerset _)
    have h1 := ht {0} (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    simp only [MultitaskInstance.obsProb, Finset.prod_singleton,
      Finset.notMem_empty, Finset.mem_singleton, ↓reduceIte,
      MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, h01, h02, not_false_eq_true, and_self,
      hp0, hq0]
    have b0 : t ∅ * (-δ / 2) ≤ 0 := hneg _ _ h0.1 (by linarith)
    have b1 : t {0} * (δ / 2) ≤ B * (δ / 2) := hpos _ _ h1.2 (by linarith)
    linarith
  · -- A = {1}
    rw [sum_powerset_singleton]
    have h0 := ht ∅ (Finset.empty_mem_powerset _)
    have h1 := ht {1} (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    simp only [MultitaskInstance.obsProb, Finset.prod_singleton,
      Finset.notMem_empty, Finset.mem_singleton, ↓reduceIte,
      MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, h01.symm, h12, not_false_eq_true, and_self,
      hp1, hq1]
    have b0 : t ∅ * (-δ) ≤ 0 := hneg _ _ h0.1 (by linarith)
    have b1 : t {1} * δ ≤ B * δ := hpos _ _ h1.2 (le_of_lt hδ0)
    linarith
  · -- A = {2}
    rw [sum_powerset_singleton]
    have h0 := ht ∅ (Finset.empty_mem_powerset _)
    have h1 := ht {2} (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    simp only [MultitaskInstance.obsProb, Finset.prod_singleton,
      Finset.notMem_empty, Finset.mem_singleton, ↓reduceIte,
      MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, h02.symm, h12.symm, not_false_eq_true, and_self,
      hp2, hq2]
    have b0 : t ∅ * (-δ) ≤ 0 := hneg _ _ h0.1 (by linarith)
    have b1 : t {2} * δ ≤ B * δ := hpos _ _ h1.2 (le_of_lt hδ0)
    linarith
  · -- A = {0, 1}
    rw [sum_powerset_pair h01]
    have h_e := ht ∅ (Finset.empty_mem_powerset _)
    have h_0 := ht {0} (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx]))
    have h_1 := ht {1} (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx]))
    have h_01 := ht {0, 1} (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    simp only [MultitaskInstance.obsProb, Finset.prod_pair h01,
      Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert,
      ↓reduceIte, h01, h01.symm, or_false, or_true,
      MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, h02, h12, not_false_eq_true, and_self,
      hp0, hq0, hp1, hq1]
    have be : t ∅ * (-δ / 2) ≤ 0 := hneg _ _ h_e.1 (by linarith)
    have b0 : t {0} * (-δ / 2) ≤ 0 := hneg _ _ h_0.1 (by linarith)
    have b01 : t {0, 1} * δ ≤ B * δ := hpos _ _ h_01.2 (le_of_lt hδ0)
    linarith
  · -- A = {0, 2}
    rw [sum_powerset_pair h02]
    have h_e := ht ∅ (Finset.empty_mem_powerset _)
    have h_0 := ht {0} (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx]))
    have h_2 := ht {2} (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx]))
    have h_02 := ht {0, 2} (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    simp only [MultitaskInstance.obsProb, Finset.prod_pair h02,
      Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert,
      ↓reduceIte, h02, h02.symm, or_false, or_true,
      MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, h01, h12.symm, not_false_eq_true, and_self,
      hp0, hq0, hp2, hq2]
    have be : t ∅ * (-δ + δ * δ / 2) ≤ 0 := hneg _ _ h_e.1 (by nlinarith)
    have b0 : t {0} * (-(δ * δ) / 2) ≤ 0 := hneg _ _ h_0.1 (by nlinarith)
    have b2 : t {2} * (δ / 2 - δ * δ / 2) ≤ B * (δ / 2 - δ * δ / 2) :=
      hpos _ _ h_2.2 (by nlinarith)
    have b02 : t {0, 2} * (δ / 2 + δ * δ / 2) ≤ B * (δ / 2 + δ * δ / 2) :=
      hpos _ _ h_02.2 (by nlinarith)
    linarith
  · -- A = {1, 2}
    rw [sum_powerset_pair h12]
    have h_e := ht ∅ (Finset.empty_mem_powerset _)
    have h_1 := ht {1} (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx]))
    have h_2 := ht {2} (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx]))
    have h_12 := ht {1, 2} (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    simp only [MultitaskInstance.obsProb, Finset.prod_pair h12,
      Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert,
      ↓reduceIte, h12, h12.symm, or_false, or_true,
      MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
      ne_eq, not_true_eq_false, false_and, h01.symm, h02.symm, not_false_eq_true, and_self,
      hp1, hq1, hp2, hq2]
    have be : t ∅ * (-δ + δ * δ) ≤ 0 := hneg _ _ h_e.1 (by nlinarith)
    have b1 : t {1} * (-(δ * δ)) ≤ 0 := hneg _ _ h_1.1 (by nlinarith)
    have b2 : t {2} * (-(δ * δ)) ≤ 0 := hneg _ _ h_2.1 (by nlinarith)
    have b12 : t {1, 2} * (δ + δ * δ) ≤ B * (δ + δ * δ) :=
      hpos _ _ h_12.2 (by nlinarith)
    linarith

/-- Non-adaptive lower bound `B_na(δ) ≥ 3 / (2 (1 + δ))` over ALL mixtures supported on `|A| ≤ 2`. -/
theorem adaptGap_nonAdapt_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {I : MultitaskInstance 3} (hIg : IsAdaptGapInstance δ I)
    {B : ℝ} {C : NonAdaptiveContract 3}
    (hCv : C.Valid (uniformAuditFamily 3 2))
    (hCb : C.BoundedBy (uniformAuditFamily 3 2) B)
    (hCic : C.ImplementsFullEffort I) :
    3 / (2 * (1 + δ)) ≤ B := by
  have hB_nn : 0 ≤ B := by
    have h0 := hCv.2.2.2 ∅ (by simp [uniformAuditFamily]) ∅ (Finset.empty_mem_powerset _)
    have h1 := hCb ∅ (by simp [uniformAuditFamily]) ∅ (Finset.empty_mem_powerset _)
    linarith
  have hshirk : ∀ j : Fin 3, I.shirkCost (Finset.univ.erase j) = I.c j := fun j => by
    unfold MultitaskInstance.shirkCost
    have hs : Finset.univ \ Finset.univ.erase j = {j} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
        Finset.mem_singleton, true_and, not_and]; tauto
    rw [hs, Finset.sum_singleton]
  have hic0 := hCic (Finset.univ.erase 0)
  have hic1 := hCic (Finset.univ.erase 1)
  have hic2 := hCic (Finset.univ.erase 2)
  rw [hshirk 0] at hic0
  rw [hshirk 1] at hic1
  rw [hshirk 2] at hic2
  have hrhs_val : (1 / 2 : ℝ) * I.c 0 + I.c 1 + I.c 2 = 3 * δ / 2 := by
    rcases hIg with ⟨hc0, _, _, hc1, _, _, hc2, _, _⟩
    linarith
  have hcomb : 3 * δ / 2 ≤
      (1 / 2 : ℝ) * (C.expectedPay I Finset.univ - C.expectedPay I (Finset.univ.erase 0)) +
      (C.expectedPay I Finset.univ - C.expectedPay I (Finset.univ.erase 1)) +
      (C.expectedPay I Finset.univ - C.expectedPay I (Finset.univ.erase 2)) := by
    linarith
  rw [nonAdaptive_expectedPay_eq_sum_F I Finset.univ hCv,
      nonAdaptive_expectedPay_eq_sum_F I (Finset.univ.erase 0) hCv,
      nonAdaptive_expectedPay_eq_sum_F I (Finset.univ.erase 1) hCv,
      nonAdaptive_expectedPay_eq_sum_F I (Finset.univ.erase 2) hCv] at hcomb
  have hlhs_rew :
      (1 / 2 : ℝ) * (∑ A ∈ uniformAuditFamily 3 2, C.μ A * ∑ Y ∈ A.powerset, I.obsProb Finset.univ A Y * C.t A Y -
          ∑ A ∈ uniformAuditFamily 3 2, C.μ A * ∑ Y ∈ A.powerset, I.obsProb (Finset.univ.erase 0) A Y * C.t A Y) +
      (∑ A ∈ uniformAuditFamily 3 2, C.μ A * ∑ Y ∈ A.powerset, I.obsProb Finset.univ A Y * C.t A Y -
          ∑ A ∈ uniformAuditFamily 3 2, C.μ A * ∑ Y ∈ A.powerset, I.obsProb (Finset.univ.erase 1) A Y * C.t A Y) +
      (∑ A ∈ uniformAuditFamily 3 2, C.μ A * ∑ Y ∈ A.powerset, I.obsProb Finset.univ A Y * C.t A Y -
          ∑ A ∈ uniformAuditFamily 3 2, C.μ A * ∑ Y ∈ A.powerset, I.obsProb (Finset.univ.erase 2) A Y * C.t A Y) =
      ∑ A ∈ uniformAuditFamily 3 2, C.μ A *
        ∑ Y ∈ A.powerset, C.t A Y *
          ((1 / 2 : ℝ) * (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 0) A Y) +
           (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 1) A Y) +
           (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 2) A Y)) := by
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => by ring
  rw [hlhs_rew] at hcomb
  have hub :
      ∑ A ∈ uniformAuditFamily 3 2, C.μ A *
        ∑ Y ∈ A.powerset, C.t A Y *
          ((1 / 2 : ℝ) * (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 0) A Y) +
           (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 1) A Y) +
           (I.obsProb Finset.univ A Y - I.obsProb (Finset.univ.erase 2) A Y)) ≤
      B * (δ * (1 + δ)) := by
    calc
      _ ≤ ∑ A ∈ uniformAuditFamily 3 2, C.μ A * (B * (δ * (1 + δ))) :=
          Finset.sum_le_sum fun A hA =>
            mul_le_mul_of_nonneg_left
              (adaptGap_dual_coeff_bound hδ0 hδ8 hIg A hA (C.t A) B hB_nn
                (fun Y hY => ⟨hCv.2.2.2 A hA Y hY, hCb A hA Y hY⟩))
              (hCv.1 A)
      _ = (∑ A ∈ uniformAuditFamily 3 2, C.μ A) * (B * (δ * (1 + δ))) :=
          (Finset.sum_mul _ _ _).symm
      _ = B * (δ * (1 + δ)) := by rw [hCv.2.2.1, one_mul]
  have hfinal : 3 * δ / 2 ≤ B * (δ * (1 + δ)) := le_trans hcomb hub
  have hden : 0 < 2 * (1 + δ) := by linarith
  refine (div_le_iff₀ hden).mpr ?_
  have hmul : 3 * δ ≤ B * (2 * (1 + δ)) * δ := by linarith
  exact le_of_mul_le_mul_right hmul hδ0

/-- Combined **Main Theorem (1c)** finite-budget adaptivity separation (`m = 3, k = 2`, ratio `→ 3/2`). -/
theorem mainTheorem1c_adaptivity_gap :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
      (∃ I : MultitaskInstance 3, I.Valid ∧ IsAdaptGapInstance δ I) ∧
      ∀ I : MultitaskInstance 3, I.Valid → IsAdaptGapInstance δ I →
        (∃ T : AuditTree 3,
          T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (3 / (3 - 4 * δ)) ∧
          TreeImplementsFullEffort I T) ∧
        (∀ (B : ℝ) (C : NonAdaptiveContract 3),
          C.Valid (uniformAuditFamily 3 2) → C.BoundedBy (uniformAuditFamily 3 2) B →
          C.ImplementsFullEffort I → 3 / (2 * (1 + δ)) ≤ B) := by
  intro δ hδ0 hδ8
  refine ⟨⟨adaptGapInst δ, adaptGapInst_valid hδ0 hδ8⟩, ?_⟩
  intro I _ hIg
  exact ⟨adaptGap_tree_upper hδ0 hδ8 hIg,
         fun B C hCv hCb hCic => adaptGap_nonAdapt_lower hδ0 hδ8 hIg hCv hCb hCic⟩

/-- Concrete rational witness **`NonVacuitySpec (NV1)`** at `δ = 1/100`
    (`B_ad ≤ 75/74`, `B_na ≥ 150/101`, exact ratio `≥ 148/101 > 1.465`). -/
theorem nonVacuity_NV1 :
    ∃ I : MultitaskInstance 3, I.Valid ∧ IsAdaptGapInstance (1 / 100) I ∧
      (∃ T : AuditTree 3,
        T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (75 / 74) ∧ TreeImplementsFullEffort I T) ∧
      (∀ (B : ℝ) (C : NonAdaptiveContract 3),
        C.Valid (uniformAuditFamily 3 2) → C.BoundedBy (uniformAuditFamily 3 2) B →
        C.ImplementsFullEffort I → (150 / 101 : ℝ) ≤ B) := by
  have h1 : (0 : ℝ) < 1 / 100 := by norm_num
  have h2 : (1 / 100 : ℝ) < 1 / 8 := by norm_num
  rcases adaptGapInst_valid h1 h2 with ⟨hIv, hIg⟩
  rcases adaptGap_tree_upper h1 h2 hIg with ⟨T, hTv, hTb, hTic⟩
  have hBad : (3 : ℝ) / (3 - 4 * (1 / 100)) = 75 / 74 := by norm_num
  have hBna : (3 : ℝ) / (2 * (1 + 1 / 100)) = 150 / 101 := by norm_num
  rw [hBad] at hTb
  refine ⟨adaptGapInst (1 / 100), hIv, hIg, ⟨T, hTv, hTb, hTic⟩, ?_⟩
  intro B C hCv hCb hCic
  have h := adaptGap_nonAdapt_lower h1 h2 hIg hCv hCb hCic
  rwa [hBna] at h

end AuditedMultitask

end
