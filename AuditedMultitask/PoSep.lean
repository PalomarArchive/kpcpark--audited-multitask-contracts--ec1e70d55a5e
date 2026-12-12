module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 2: Separable Optima, Identical Min-Pay, PoSep = k, and Fail-Fast Savings

Proves:
- `FoundationSpec (F3)` (exact `A3` `k = m` recovery and Laux `mc / (1 - ρ^m)` formula).
- `FoundationSpec (F4)` (general `SeparableAuditContract` exact `Min-Pay` and `Min-Budget` optima).
- `FoundationSpec (F5)` (classical Mitten 1960 / Simon–Kadane 1975 adjacent-swap screening rule).
- `MainTheorem1Spec (1b)` (identical-task `mc / (1 - ρ^k)` closed form, universal `PoSep ≤ k`,
  and asymptotic tightness `> k - ε` for both `Min-Pay` and `Min-Budget`).
- `MainTheorem1Spec (1c)` (universal `≤ k` adaptivity-gap upper bound and division-free
  fail-fast sequential AoN verification savings `v ∑_{r < k} p^r`).
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. General `SeparableAuditContract` Exact Optima (`FoundationSpec (F4)`) -/

lemma sum_obsProb_mem {m : ℕ} (I : MultitaskInstance m) (S A : Finset (Fin m))
    {i : Fin m} (hi : i ∈ A) :
    ∑ Y ∈ A.powerset, I.obsProb S A Y * (if i ∈ Y then (1 : ℝ) else 0) = I.succProb S i := by
  classical
  have hA : A = insert i (A.erase i) := (Finset.insert_erase hi).symm
  have hni : i ∉ A.erase i := Finset.notMem_erase i A
  conv_lhs => rw [hA]
  rw [Finset.powerset_insert, Finset.sum_union]
  · have h1 : ∑ Y ∈ (A.erase i).powerset,
        I.obsProb S (insert i (A.erase i)) Y * (if i ∈ Y then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun Y hY => ?_
      have hiY : i ∉ Y := fun h => hni (Finset.mem_powerset.mp hY h)
      simp [hiY]
    have h2 : ∑ Y ∈ (A.erase i).powerset.image (insert i),
        I.obsProb S (insert i (A.erase i)) Y * (if i ∈ Y then (1 : ℝ) else 0) =
        I.succProb S i := by
      rw [Finset.sum_image]
      · have hrew : ∀ Y ∈ (A.erase i).powerset,
            I.obsProb S (insert i (A.erase i)) (insert i Y) *
              (if i ∈ insert i Y then (1 : ℝ) else 0) =
            I.succProb S i * I.obsProb S (A.erase i) Y := by
          intro Y _
          unfold MultitaskInstance.obsProb
          rw [Finset.prod_insert hni]
          simp only [Finset.mem_insert_self, ↓reduceIte, mul_one]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hji]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, obsProb_sum_one, mul_one]
      · intro Y₁ hY₁ Y₂ hY₂ heq
        have h1i : i ∉ Y₁ := fun h => hni (Finset.mem_powerset.mp hY₁ h)
        have h2i : i ∉ Y₂ := fun h => hni (Finset.mem_powerset.mp hY₂ h)
        have := congrArg (fun t => t.erase i) heq
        simpa [Finset.erase_insert h1i, Finset.erase_insert h2i] using this
    rw [h1, h2, zero_add]
  · rw [Finset.disjoint_left]
    intro Y hY hY'
    rcases Finset.mem_image.mp hY' with ⟨Y', _, rfl⟩
    exact hni (Finset.mem_powerset.mp hY (Finset.mem_insert_self i Y'))

lemma sum_obsProb_ite {m : ℕ} (I : MultitaskInstance m) (S A : Finset (Fin m))
    {i : Fin m} (hi : i ∈ A) (a b : ℝ) :
    ∑ Y ∈ A.powerset, I.obsProb S A Y * (if i ∈ Y then a else b) =
      I.succProb S i * a + (1 - I.succProb S i) * b := by
  have hsplit : ∀ Y ∈ A.powerset,
      I.obsProb S A Y * (if i ∈ Y then a else b) =
        (a - b) * (I.obsProb S A Y * (if i ∈ Y then (1 : ℝ) else 0)) +
          b * I.obsProb S A Y := by
    intro Y _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_obsProb_mem I S A hi, obsProb_sum_one]
  ring

lemma separable_expectedPay_eq_sum_tasks {m : ℕ} {F : Finset (Finset (Fin m))}
    (I : MultitaskInstance m) (S : Finset (Fin m)) {C : SeparableAuditContract m}
    (hC : C.Valid F) :
    C.expectedPay I S =
      ∑ i : Fin m,
        (I.succProb S i * (∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i true) +
         (1 - I.succProb S i) * (∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i false)) := by
  classical
  have hsumF : C.expectedPay I S =
      ∑ A ∈ F, C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.totalTransfer A Y := by
    unfold SeparableAuditContract.expectedPay
    symm
    refine Finset.sum_subset (Finset.subset_univ F) fun A _ hAF => ?_
    rw [hC.2.1 A hAF, zero_mul]
  rw [hsumF]
  have hinner : ∀ A ∈ F,
      C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.totalTransfer A Y =
      ∑ i ∈ A, (I.succProb S i * (C.μ A * C.tTask A i true) +
        (1 - I.succProb S i) * (C.μ A * C.tTask A i false)) := by
    intro A _
    unfold SeparableAuditContract.totalTransfer
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : ∑ Y ∈ A.powerset, C.μ A *
        (I.obsProb S A Y * (if i ∈ Y then C.tTask A i true else C.tTask A i false)) =
        C.μ A * ∑ Y ∈ A.powerset,
          I.obsProb S A Y * (if i ∈ Y then C.tTask A i true else C.tTask A i false) :=
      (Finset.mul_sum _ _ _).symm
    rw [h1, sum_obsProb_ite I S A hi]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hswap : ∀ A ∈ F,
      ∑ i ∈ A, (I.succProb S i * (C.μ A * C.tTask A i true) +
        (1 - I.succProb S i) * (C.μ A * C.tTask A i false)) =
      ∑ i : Fin m, if i ∈ A then
        (I.succProb S i * (C.μ A * C.tTask A i true) +
          (1 - I.succProb S i) * (C.μ A * C.tTask A i false)) else 0 := by
    intro A _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma separable_alpha_lower {m : ℕ} {F : Finset (Finset (Fin m))}
    {I : MultitaskInstance m} (hI : I.Valid) {C : SeparableAuditContract m}
    (hC : C.Valid F) (hCic : C.ImplementsFullEffort I) (i : Fin m) :
    I.c i / (I.p i - I.q i) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i true := by
  let α : Fin m → ℝ := fun j => ∑ A ∈ F.filter (fun A => j ∈ A), C.μ A * C.tTask A j true
  let β : Fin m → ℝ := fun j => ∑ A ∈ F.filter (fun A => j ∈ A), C.μ A * C.tTask A j false
  have hβ_nn : 0 ≤ β i := Finset.sum_nonneg fun A hA =>
    mul_nonneg (hC.1 A) (hC.2.2.2 A (Finset.mem_filter.mp hA).1 i (Finset.mem_filter.mp hA).2 false)
  have hshirk : I.shirkCost (Finset.univ.erase i) = I.c i := by
    unfold MultitaskInstance.shirkCost
    have hs : Finset.univ \ Finset.univ.erase i = {i} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
        Finset.mem_singleton, true_and, not_and]; tauto
    rw [hs, Finset.sum_singleton]
  have hic := hCic (Finset.univ.erase i)
  rw [hshirk, separable_expectedPay_eq_sum_tasks I Finset.univ hC,
      separable_expectedPay_eq_sum_tasks I (Finset.univ.erase i) hC,
      ← Finset.sum_sub_distrib] at hic
  have hdiff :
      ∑ j : Fin m,
        ((I.succProb Finset.univ j * α j + (1 - I.succProb Finset.univ j) * β j) -
         (I.succProb (Finset.univ.erase i) j * α j +
           (1 - I.succProb (Finset.univ.erase i) j) * β j)) =
      (I.p i - I.q i) * (α i - β i) := by
    rw [Finset.sum_eq_single i]
    · simp only [MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase,
        ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      ring
    · intro j _ hji
      simp [MultitaskInstance.succProb, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change I.c i ≤ ∑ j : Fin m,
    ((I.succProb Finset.univ j * α j + (1 - I.succProb Finset.univ j) * β j) -
     (I.succProb (Finset.univ.erase i) j * α j +
       (1 - I.succProb (Finset.univ.erase i) j) * β j)) at hic
  rw [hdiff] at hic
  have hpq : 0 < I.p i - I.q i := hI.p_sub_q_pos i
  refine (div_le_iff₀ hpq).mpr ?_
  nlinarith

theorem separable_minPay_lower {m : ℕ} {F : Finset (Finset (Fin m))}
    {I : MultitaskInstance m} (hI : I.Valid) {C : SeparableAuditContract m}
    (hC : C.Valid F) (hCic : C.ImplementsFullEffort I) :
    sepMinPayOpt I ≤ C.expectedPay I Finset.univ := by
  rw [separable_expectedPay_eq_sum_tasks I Finset.univ hC]
  unfold sepMinPayOpt
  refine Finset.sum_le_sum fun i _ => ?_
  have hα := separable_alpha_lower hI hC hCic i
  have hβ : 0 ≤ ∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i false :=
    Finset.sum_nonneg fun A hA =>
      mul_nonneg (hC.1 A) (hC.2.2.2 A (Finset.mem_filter.mp hA).1 i (Finset.mem_filter.mp hA).2 false)
  have hterm : I.c i / (1 - I.rho i) = I.p i * (I.c i / (I.p i - I.q i)) := by
    unfold MultitaskInstance.rho
    have hp : I.p i ≠ 0 := ne_of_gt (hI.p_pos i)
    have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
    field_simp [hp, hpq]
  simp only [MultitaskInstance.succProb, Finset.mem_univ, ↓reduceIte]
  have hp : 0 ≤ I.p i := le_of_lt (hI.p_pos i)
  have h1p : 0 ≤ 1 - I.p i := sub_nonneg.mpr (hI.2.2.2 i)
  rw [hterm]
  nlinarith

theorem separable_minPay_attain {m k : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : SeparableAuditContract m,
      C.Valid (uniformAuditFamily m k) ∧ C.ImplementsFullEffort I ∧
      C.expectedPay I Finset.univ = sepMinPayOpt I := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.zero_lt_one) (le_trans hk1 hkm))
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let C : SeparableAuditContract m :=
    { μ := fun A => if A.card = 1 then 1 / (m : ℝ) else 0
      tTask := fun _ i b => if b then (m : ℝ) * I.c i / (I.p i - I.q i) else 0 }
  have hsing_mem : ∀ i : Fin m, ({i} : Finset (Fin m)) ∈ uniformAuditFamily m k := by
    intro i; simp [uniformAuditFamily, hk1]
  have hCval : C.Valid (uniformAuditFamily m k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A; simp only [C]; split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hm_pos)
      · exact le_refl 0
    · intro A hAF
      simp only [C]
      split_ifs with h1
      · exfalso; apply hAF
        simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rfl
    · simp only [C]
      rw [← Finset.sum_filter]
      have hfil : (uniformAuditFamily m k).filter (fun A => A.card = 1) =
          Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m))) := by
        ext A
        simp only [Finset.mem_filter, uniformAuditFamily, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.card_eq_one]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨by simpa using hk1, ⟨i, rfl⟩⟩
      rw [hfil, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    · intro A _ i _ b
      simp only [C]
      cases b
      · exact le_refl 0
      · exact div_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt (hI.1 i)))
          (le_of_lt (hI.p_sub_q_pos i))
  have hE : ∀ S : Finset (Fin m),
      C.expectedPay I S = ∑ i : Fin m, I.succProb S i * (I.c i / (I.p i - I.q i)) := by
    intro S
    rw [separable_expectedPay_eq_sum_tasks I S hCval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hβ0 : ∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A),
        C.μ A * C.tTask A i false = 0 :=
      Finset.sum_eq_zero fun A _ => by simp [C]
    have hα : ∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A),
        C.μ A * C.tTask A i true = I.c i / (I.p i - I.q i) := by
      rw [Finset.sum_eq_single ({i} : Finset (Fin m))]
      · simp only [C, Finset.card_singleton, ↓reduceIte]
        have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
        field_simp [hm_ne, hpq]
      · intro A hA hne
        have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
        have hc : A.card ≠ 1 := by
          intro h1
          rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
          have : i = j := Finset.mem_singleton.mp hiA
          exact hne (by subst this; rfl)
        simp [C, hc]
      · intro hni
        exact absurd (Finset.mem_filter.mpr ⟨hsing_mem i, Finset.mem_singleton_self i⟩) hni
    rw [hα, hβ0, mul_zero, add_zero]
  refine ⟨C, hCval, ?_, ?_⟩
  · intro S
    rw [hE Finset.univ, hE S, ← Finset.sum_sub_distrib]
    have hfil : Finset.univ.filter (fun i : Fin m => i ∉ S) = Finset.univ \ S := by
      ext x; simp
    unfold MultitaskInstance.shirkCost
    rw [← hfil, Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_).symm
    unfold MultitaskInstance.succProb
    by_cases hiS : i ∈ S
    · simp [hiS]
    · simp only [Finset.mem_univ, ↓reduceIte, hiS, not_false_eq_true]
      have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
      field_simp [hpq]
  · rw [hE Finset.univ]
    unfold sepMinPayOpt
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [MultitaskInstance.succProb, Finset.mem_univ, ↓reduceIte]
    unfold MultitaskInstance.rho
    have hp : I.p i ≠ 0 := ne_of_gt (hI.p_pos i)
    have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
    field_simp [hp, hpq]

theorem separable_minBudget_lower {m : ℕ} {F : Finset (Finset (Fin m))}
    {I : MultitaskInstance m} (hI : I.Valid) (B : ℝ) {C : SeparableAuditContract m}
    (hC : C.Valid F) (hCb : C.BoundedBy F B) (hCic : C.ImplementsFullEffort I) :
    sepMinBudgetOpt I ≤ B := by
  classical
  have hstep1 : sepMinBudgetOpt I ≤
      ∑ i : Fin m, ∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i true :=
    Finset.sum_le_sum fun i _ => separable_alpha_lower hI hC hCic i
  have hswap : ∑ i : Fin m, ∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i true =
      ∑ A ∈ F, C.μ A * C.totalTransfer A A := by
    have h1 : ∀ i : Fin m,
        ∑ A ∈ F.filter (fun A => i ∈ A), C.μ A * C.tTask A i true =
        ∑ A ∈ F, if i ∈ A then C.μ A * C.tTask A i true else 0 := fun i => Finset.sum_filter _ _
    conv_lhs => arg 2; ext A; rw [h1 A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun i : Fin m => i ∈ A) = A := by ext x; simp
    rw [hfil, ← Finset.mul_sum]
    congr 1
    unfold SeparableAuditContract.totalTransfer
    refine Finset.sum_congr rfl fun i hi => by simp [hi]
  have hstep2 : ∑ A ∈ F, C.μ A * C.totalTransfer A A ≤ B := by
    calc
      ∑ A ∈ F, C.μ A * C.totalTransfer A A
          ≤ ∑ A ∈ F, C.μ A * B := Finset.sum_le_sum fun A hA =>
              mul_le_mul_of_nonneg_left
                (hCb A hA A (Finset.mem_powerset.mpr (Finset.Subset.refl A))) (hC.1 A)
      _ = (∑ A ∈ F, C.μ A) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hC.2.2.1, one_mul]
  exact le_trans hstep1 (hswap ▸ hstep2)

theorem separable_minBudget_attain {m k : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : SeparableAuditContract m,
      C.Valid (uniformAuditFamily m k) ∧
      C.BoundedBy (uniformAuditFamily m k) (sepMinBudgetOpt I) ∧
      C.ImplementsFullEffort I := by
  classical
  have hm : 1 ≤ m := le_trans hk1 hkm
  let B : ℝ := sepMinBudgetOpt I
  have hB_pos : 0 < B := Finset.sum_pos
    (fun i _ => div_pos (hI.1 i) (hI.p_sub_q_pos i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  let C : SeparableAuditContract m :=
    { μ := fun A => if A.card = 1 then (∑ i ∈ A, I.c i / (I.p i - I.q i)) / B else 0
      tTask := fun A _ b => if A.card = 1 ∧ b = true then B else 0 }
  have hsing_mem : ∀ i : Fin m, ({i} : Finset (Fin m)) ∈ uniformAuditFamily m k := by
    intro i; simp [uniformAuditFamily, hk1]
  have hCval : C.Valid (uniformAuditFamily m k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A; simp only [C]; split_ifs
      · exact div_nonneg
          (Finset.sum_nonneg fun i _ => div_nonneg (le_of_lt (hI.1 i)) (le_of_lt (hI.p_sub_q_pos i)))
          (le_of_lt hB_pos)
      · exact le_refl 0
    · intro A hAF
      simp only [C]
      split_ifs with h1
      · exfalso; apply hAF
        simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rfl
    · simp only [C]
      rw [← Finset.sum_filter]
      have hfil : (uniformAuditFamily m k).filter (fun A => A.card = 1) =
          Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m))) := by
        ext A
        simp only [Finset.mem_filter, uniformAuditFamily, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.card_eq_one]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨by simpa using hk1, ⟨i, rfl⟩⟩
      rw [hfil, Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
      simp only [Finset.sum_singleton, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ hB_ne
    · intro A _ _ _ b
      simp only [C]
      split_ifs
      · exact le_of_lt hB_pos
      · exact le_refl 0
  have hCb : C.BoundedBy (uniformAuditFamily m k) B := by
    intro A _ Y _
    unfold SeparableAuditContract.totalTransfer
    by_cases h1 : A.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
      simp only [Finset.sum_singleton, C, Finset.card_singleton, true_and]
      split_ifs <;> linarith
    · have h0 : ∑ i ∈ A, (if i ∈ Y then C.tTask A i true else C.tTask A i false) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [C, h1]
      rw [h0]
      exact le_of_lt hB_pos
  have hE : ∀ S : Finset (Fin m),
      C.expectedPay I S = ∑ i : Fin m, I.succProb S i * (I.c i / (I.p i - I.q i)) := by
    intro S
    rw [separable_expectedPay_eq_sum_tasks I S hCval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hβ0 : ∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A),
        C.μ A * C.tTask A i false = 0 :=
      Finset.sum_eq_zero fun A _ => by simp [C]
    have hα : ∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A),
        C.μ A * C.tTask A i true = I.c i / (I.p i - I.q i) := by
      rw [Finset.sum_eq_single ({i} : Finset (Fin m))]
      · simp only [C, Finset.card_singleton, Finset.sum_singleton, ↓reduceIte, and_self]
        field_simp [hB_ne]
      · intro A hA hne
        have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
        have hc : A.card ≠ 1 := by
          intro h1
          rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
          have : i = j := Finset.mem_singleton.mp hiA
          exact hne (by subst this; rfl)
        simp [C, hc]
      · intro hni
        exact absurd (Finset.mem_filter.mpr ⟨hsing_mem i, Finset.mem_singleton_self i⟩) hni
    rw [hα, hβ0, mul_zero, add_zero]
  refine ⟨C, hCval, hCb, ?_⟩
  intro S
  rw [hE Finset.univ, hE S, ← Finset.sum_sub_distrib]
  have hfil : Finset.univ.filter (fun i : Fin m => i ∉ S) = Finset.univ \ S := by
    ext x; simp
  unfold MultitaskInstance.shirkCost
  rw [← hfil, Finset.sum_filter]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_).symm
  unfold MultitaskInstance.succProb
  by_cases hiS : i ∈ S
  · simp [hiS]
  · simp only [Finset.mem_univ, ↓reduceIte, hiS, not_false_eq_true]
    have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
    field_simp [hpq]

/-! ### 2. Identical-Task Closed Form (`mc / (1 - ρ^k)`), `A3` Recovery (`F3`) & Universal `PoSep ≤ k` -/

lemma IdenticalParams.Valid.toMultitask_valid {P : IdenticalParams} (hP : P.Valid) (m : ℕ) :
    (P.toMultitask m).Valid :=
  ⟨fun _ => hP.1, fun _ => hP.2.1, fun _ => hP.2.2.1, fun _ => hP.2.2.2⟩

lemma IdenticalParams.Valid.p_pos {P : IdenticalParams} (hP : P.Valid) : 0 < P.p :=
  lt_of_le_of_lt hP.2.1 hP.2.2.1

lemma IdenticalParams.Valid.rho_nonneg {P : IdenticalParams} (hP : P.Valid) : 0 ≤ P.rho :=
  div_nonneg hP.2.1 (le_of_lt hP.p_pos)

lemma IdenticalParams.Valid.rho_lt_one {P : IdenticalParams} (hP : P.Valid) : P.rho < 1 :=
  (div_lt_one hP.p_pos).mpr hP.2.2.1

lemma IdenticalParams.Valid.one_sub_rho_pow_pos {P : IdenticalParams} (hP : P.Valid)
    {k : ℕ} (hk : 1 ≤ k) : 0 < 1 - P.rho ^ k := by
  have hlt : P.rho ^ k < 1 := pow_lt_one₀ hP.rho_nonneg hP.rho_lt_one (by omega)
  linarith

lemma uniformAuditFamily_self (m : ℕ) : uniformAuditFamily m m = Finset.univ := by
  ext A
  simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have := Finset.card_le_univ A
  simpa [Fintype.card_fin] using this

/-- Discrete concavity / chord inequality: `r (1 - ρ^k) ≤ k (1 - ρ^r)` for `r ≤ k`, `0 ≤ ρ ≤ 1`. -/
lemma chord_one_sub_pow {r k : ℕ} {ρ : ℝ} (hrk : r ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (r : ℝ) * (1 - ρ ^ k) ≤ (k : ℝ) * (1 - ρ ^ r) := by
  have hgeom : ∀ n : ℕ, 1 - ρ ^ n = (1 - ρ) * ∑ j ∈ Finset.range n, ρ ^ j := fun n => by
    have h := geom_sum_mul ρ n
    linarith
  rw [hgeom k, hgeom r]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hsplit : Finset.range k = Finset.range r ∪ Finset.Ico r k := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range r) (Finset.Ico r k) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range] at hj1
    simp only [Finset.mem_Ico] at hj2
    omega
  have hlower : (r : ℝ) * ρ ^ r ≤ ∑ j ∈ Finset.range r, ρ ^ j := by
    calc
      (r : ℝ) * ρ ^ r = ∑ _j ∈ Finset.range r, ρ ^ r := by simp
      _ ≤ ∑ j ∈ Finset.range r, ρ ^ j :=
          Finset.sum_le_sum fun j hj =>
            pow_le_pow_of_le_one hρ0 hρ1 (le_of_lt (Finset.mem_range.mp hj))
  have hupper : ∑ j ∈ Finset.Ico r k, ρ ^ j ≤ ((k - r : ℕ) : ℝ) * ρ ^ r := by
    calc
      ∑ j ∈ Finset.Ico r k, ρ ^ j ≤ ∑ _j ∈ Finset.Ico r k, ρ ^ r :=
          Finset.sum_le_sum fun j hj =>
            pow_le_pow_of_le_one hρ0 hρ1 (Finset.mem_Ico.mp hj).1
      _ = ((k - r : ℕ) : ℝ) * ρ ^ r := by simp [Nat.card_Ico]
  have hkr : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
  have hinner : (r : ℝ) * ∑ j ∈ Finset.range k, ρ ^ j ≤
      (k : ℝ) * ∑ j ∈ Finset.range r, ρ ^ j := by
    rw [hsplit, Finset.sum_union hdisj]
    have hkr_nn : 0 ≤ ((k - r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hlower hkr_nn
    have h2 := mul_le_mul_of_nonneg_left hupper hr_nn
    rw [hkr] at h1 h2
    linarith
  have := mul_le_mul_of_nonneg_left hinner h1ρ
  linarith

/-- Double-counting identity for `∑_{|A|=k} |A \ S|` over `Fin m`. -/
lemma sum_card_sdiff_powersetCard {m k : ℕ} (S : Finset (Fin m)) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ((A \ S).card : ℝ)) * (m : ℝ) =
      ((Finset.univ \ S).card : ℝ) * (k : ℝ) * (Nat.choose m k : ℝ) := by
  classical
  have hnat : ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), (A \ S).card =
      (Finset.univ \ S).card * Nat.choose (m - 1) (k - 1) := by
    have h1 : ∀ A : Finset (Fin m),
        (A \ S).card = ∑ i ∈ Finset.univ \ S, if i ∈ A then 1 else 0 := by
      intro A
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    conv_lhs => arg 2; ext A; rw [h1 A]
    rw [Finset.sum_comm]
    have h2 : ∀ i ∈ Finset.univ \ S,
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), (if i ∈ A then 1 else 0) =
        Nat.choose (m - 1) (k - 1) := by
      intro i _
      rw [← Finset.card_filter]
      have hbij :
          (Finset.powersetCard (k - 1) ((Finset.univ : Finset (Fin m)).erase i)).image (insert i) =
          (Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter (fun A => i ∈ A) := by
        ext A
        simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨B, ⟨hBsub, hBcard⟩, rfl⟩
          have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
          refine ⟨?_, Finset.mem_insert_self i B⟩
          rw [Finset.card_insert_of_notMem hiB, hBcard]
          omega
        · rintro ⟨hAcard, hiA⟩
          refine ⟨A.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiA⟩
          · intro x hx
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
          · rw [Finset.card_erase_of_mem hiA, hAcard]
      rw [← hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
      · intro B₁ hB₁ B₂ hB₂ heq
        have h1i : i ∉ B₁ := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₁).1 h)).1 rfl
        have h2i : i ∉ B₂ := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₂).1 h)).1 rfl
        have := congrArg (fun t => t.erase i) heq
        simpa [Finset.erase_insert h1i, Finset.erase_insert h2i] using this
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hbinom : m * Nat.choose (m - 1) (k - 1) = k * Nat.choose m k := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hk1' : k = (k - 1) + 1 := by omega
    have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
    rw [← hm1, ← hk1'] at h
    linarith
  have hnat_mul :
      (∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), (A \ S).card) * m =
      (Finset.univ \ S).card * k * Nat.choose m k := by
    rw [hnat, mul_assoc, mul_comm (Nat.choose (m - 1) (k - 1)) m, hbinom, mul_assoc]
  exact_mod_cast hnat_mul

/-- Lower bound for identical-task `Min-Pay` over ALL adaptive depth-`k` trees. -/
theorem identical_minPay_lower {m k : ℕ} {P : IdenticalParams}
    (hP : P.Valid) (hk1 : 1 ≤ k) (_hkm : k ≤ m)
    (T : AuditTree m) (hTv : T.Valid (uniformAuditFamily m k)) (hTnn : T.NonnegPay)
    (hTic : TreeImplementsFullEffort (P.toMultitask m) T) :
    (m : ℝ) * P.c / (1 - P.rho ^ k) ≤ T.expectedPay (P.toMultitask m) Finset.univ := by
  have hI : (P.toMultitask m).Valid := hP.toMultitask_valid m
  rcases adaptive_to_minPayLP hI (uniformAuditFamily_downwardClosed m k) T hTv hTnn hTic with
    ⟨w, hw, hsum⟩
  have hS0 := hw.2.2 ∅
  have hshirk0 : (P.toMultitask m).shirkCost ∅ = (m : ℝ) * P.c := by
    simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
  rw [hshirk0] at hS0
  have hbound : ∑ A ∈ uniformAuditFamily m k,
      w A * (1 - ∏ i ∈ A \ ∅, (P.toMultitask m).rho i) ≤
      (∑ A ∈ uniformAuditFamily m k, w A) * (1 - P.rho ^ k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun A hA => ?_
    have hcard : A.card ≤ k := (Finset.mem_filter.mp hA).2
    have hprod : ∏ i ∈ A \ ∅, (P.toMultitask m).rho i = P.rho ^ A.card := by
      rw [Finset.sdiff_empty]
      have hcongr : ∀ i ∈ A, (P.toMultitask m).rho i = P.rho := fun _ _ => rfl
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [hprod]
    have hpow : P.rho ^ k ≤ P.rho ^ A.card :=
      pow_le_pow_of_le_one hP.rho_nonneg (le_of_lt hP.rho_lt_one) hcard
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 A)
    linarith
  have hpos : 0 < 1 - P.rho ^ k := hP.one_sub_rho_pow_pos hk1
  refine (div_le_iff₀ hpos).mpr ?_
  rw [← hsum]
  exact le_trans hS0 hbound

/-- Uniform `k`-subset LP weights for identical-task `Min-Pay`. -/
theorem identical_minPayLP_attain {m k : ℕ} {P : IdenticalParams}
    (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ w : Finset (Fin m) → ℝ,
      MinPayLPFeasible (P.toMultitask m) (uniformAuditFamily m k) w ∧
      (∀ A, A.card ≠ k → w A = 0) ∧
      ∑ A ∈ uniformAuditFamily m k, w A = (m : ℝ) * P.c / (1 - P.rho ^ k) := by
  classical
  let W : ℝ := (m : ℝ) * P.c / (1 - P.rho ^ k)
  let N : ℝ := (Nat.choose m k : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hden_pos : 0 < 1 - P.rho ^ k := hP.one_sub_rho_pow_pos hk1
  have hden_ne : 1 - P.rho ^ k ≠ 0 := ne_of_gt hden_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkm))
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hW_nn : 0 ≤ W := div_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hP.1)) (le_of_lt hden_pos)
  let w : Finset (Fin m) → ℝ := fun A => if A.card = k then W / N else 0
  have hfil : (uniformAuditFamily m k).filter (fun A => A.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext A
    simp only [Finset.mem_filter, uniformAuditFamily, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨le_of_eq h, h⟩
  have hsum : ∑ A ∈ uniformAuditFamily m k, w A = W := by
    simp only [w]
    rw [← Finset.sum_filter, hfil, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [N]
    rw [mul_div_cancel₀ W hN_ne]
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_, hsum⟩
  · intro A; simp only [w]; split_ifs
    · exact div_nonneg hW_nn (le_of_lt hN_pos)
    · exact le_refl 0
  · intro A hAF
    simp only [w]
    split_ifs with hkA
    · exfalso; apply hAF
      simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rfl
  · intro S
    have hshirk : (P.toMultitask m).shirkCost S = ((Finset.univ \ S).card : ℝ) * P.c := by
      simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
    rw [hshirk]
    have hlhs : ∑ A ∈ uniformAuditFamily m k,
        w A * (1 - ∏ i ∈ A \ S, (P.toMultitask m).rho i) =
        (W / N) * ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          (1 - P.rho ^ (A \ S).card) := by
      have h1 : ∀ A ∈ uniformAuditFamily m k,
          w A * (1 - ∏ i ∈ A \ S, (P.toMultitask m).rho i) =
          if A.card = k then (W / N) * (1 - P.rho ^ (A \ S).card) else 0 := by
        intro A _
        simp only [w]
        split_ifs
        · have hcongr : ∀ i ∈ A \ S, (P.toMultitask m).rho i = P.rho := fun _ _ => rfl
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        · ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, hfil, ← Finset.mul_sum]
    rw [hlhs]
    have hchord :
        ((1 - P.rho ^ k) / (k : ℝ)) *
          ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ((A \ S).card : ℝ) ≤
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          (1 - P.rho ^ (A \ S).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hcardA : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hle : (A \ S).card ≤ k := hcardA ▸ Finset.card_le_card Finset.sdiff_subset
      have hc := chord_one_sub_pow hle hP.rho_nonneg (le_of_lt hP.rho_lt_one)
      have := (div_le_iff₀ hk_pos).mpr (by linarith : ((A \ S).card : ℝ) * (1 - P.rho ^ k) ≤ (1 - P.rho ^ (A \ S).card) * (k : ℝ))
      linarith [show ((1 - P.rho ^ k) / (k : ℝ)) * ((A \ S).card : ℝ) = ((A \ S).card : ℝ) * (1 - P.rho ^ k) / (k : ℝ) by ring]
    have hdc := sum_card_sdiff_powersetCard S hk1 hkm
    have hsum_eq :
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ((A \ S).card : ℝ) =
        ((Finset.univ \ S).card : ℝ) * (k : ℝ) * N / (m : ℝ) := by
      exact (eq_div_iff hm_ne).mpr hdc
    have hWN_nn : 0 ≤ W / N := div_nonneg hW_nn (le_of_lt hN_pos)
    have hmul := mul_le_mul_of_nonneg_left hchord hWN_nn
    rw [hsum_eq] at hmul
    have hsimp : (W / N) * (((1 - P.rho ^ k) / (k : ℝ)) *
        (((Finset.univ \ S).card : ℝ) * (k : ℝ) * N / (m : ℝ))) =
        ((Finset.univ \ S).card : ℝ) * P.c := by
      simp only [W]
      field_simp [hN_ne, hden_ne, hk_ne, hm_ne]
    linarith
  · intro A hne; simp [w, hne]

/-- Exact attainment of identical-task `Min-Pay` by a uniform `k`-subset AoN contract. -/
theorem identical_minPay_attain {m k : ℕ} {P : IdenticalParams}
    (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : NonAdaptiveContract m,
      C.Valid (uniformAuditFamily m k) ∧ C.IsAoN (uniformAuditFamily m k) ∧
      C.ImplementsFullEffort (P.toMultitask m) ∧
      C.expectedPay (P.toMultitask m) Finset.univ = (m : ℝ) * P.c / (1 - P.rho ^ k) := by
  rcases identical_minPayLP_attain hP hk1 hkm with ⟨w, hw, _, hsum⟩
  rcases minPayLP_to_aon (hP.toMultitask_valid m) (uniformAuditFamily_downwardClosed m k) w hw with
    ⟨C, hCv, hCaon, hCic, hCpay⟩
  exact ⟨C, hCv, hCaon, hCic, hCpay.trans hsum⟩

/-- **FoundationSpec (F3):** Exact recovery of `A3` (`k = m` full observation) & Laux formula. -/
theorem foundation_F3_recovery {m : ℕ} (P : IdenticalParams) (hP : P.Valid) (hm : 1 ≤ m) :
    uniformAuditFamily m m = Finset.univ ∧
    (∀ T : AuditTree m,
      T.Valid Finset.univ → T.NonnegPay → TreeImplementsFullEffort (P.toMultitask m) T →
      (m : ℝ) * P.c / (1 - P.rho ^ m) ≤ T.expectedPay (P.toMultitask m) Finset.univ) ∧
    (∃ C : NonAdaptiveContract m,
      C.Valid Finset.univ ∧ C.IsAoN Finset.univ ∧ C.ImplementsFullEffort (P.toMultitask m) ∧
      C.expectedPay (P.toMultitask m) Finset.univ = (m : ℝ) * P.c / (1 - P.rho ^ m)) := by
  have heq := uniformAuditFamily_self m
  refine ⟨heq, ?_, ?_⟩
  · intro T hTv hTnn hTic
    rw [← heq] at hTv
    exact identical_minPay_lower hP hm (le_refl m) T hTv hTnn hTic
  · rcases identical_minPay_attain hP hm (le_refl m) with ⟨C, hCv, hCaon, hCic, hCpay⟩
    rw [heq] at hCv hCaon
    exact ⟨C, hCv, hCaon, hCic, hCpay⟩

/-- Universal `PoSep_MinPay(m, k) ≤ k` across all heterogeneous instances & adaptive trees. -/
theorem posep_minPay_upper {m k : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (_hk1 : 1 ≤ k) (_hkm : k ≤ m)
    (T : AuditTree m) (hTv : T.Valid (uniformAuditFamily m k)) (hTnn : T.NonnegPay)
    (hTic : TreeImplementsFullEffort I T) :
    sepMinPayOpt I ≤ (k : ℝ) * T.expectedPay I Finset.univ := by
  classical
  rcases adaptive_to_minPayLP hI (uniformAuditFamily_downwardClosed m k) T hTv hTnn hTic with
    ⟨w, hw, hsum⟩
  have hsingle : ∀ i : Fin m,
      I.c i / (1 - I.rho i) ≤
        ∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A), w A := by
    intro i
    have hic := hw.2.2 (Finset.univ.erase i)
    have hshirk : I.shirkCost (Finset.univ.erase i) = I.c i := by
      unfold MultitaskInstance.shirkCost
      have hs : Finset.univ \ Finset.univ.erase i = {i} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
          Finset.mem_singleton, true_and, not_and]; tauto
      rw [hs, Finset.sum_singleton]
    rw [hshirk] at hic
    have hrhs : ∑ A ∈ uniformAuditFamily m k,
        w A * (1 - ∏ j ∈ A \ Finset.univ.erase i, I.rho j) =
        (∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A), w A) * (1 - I.rho i) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hiA : i ∈ A
      · have hs : A \ Finset.univ.erase i = {i} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
            Finset.mem_singleton, and_true, not_not]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hiA, h⟩⟩
        rw [hs, Finset.prod_singleton]
        simp only [hiA, ↓reduceIte]
      · have hs : A \ Finset.univ.erase i = ∅ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
            Finset.notMem_empty, and_true, not_not, iff_false, not_and]
          intro hxA hxi; exact hiA (hxi ▸ hxA)
        rw [hs, Finset.prod_empty, sub_self, mul_zero]
        simp only [hiA, ↓reduceIte]
    rw [hrhs] at hic
    have h1r : 0 < 1 - I.rho i := sub_pos.mpr (hI.rho_lt_one i)
    exact (div_le_iff₀ h1r).mpr hic
  calc
    sepMinPayOpt I
        ≤ ∑ i : Fin m, ∑ A ∈ (uniformAuditFamily m k).filter (fun A => i ∈ A), w A :=
          Finset.sum_le_sum fun i _ => hsingle i
    _ = ∑ A ∈ uniformAuditFamily m k, (A.card : ℝ) * w A := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_filter]
          have hfil : Finset.univ.filter (fun i : Fin m => i ∈ A) = A := by ext x; simp
          rw [hfil, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ uniformAuditFamily m k, (k : ℝ) * w A := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hle : (A.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hA).2
          exact mul_le_mul_of_nonneg_right hle (hw.1 A)
    _ = (k : ℝ) * ∑ A ∈ uniformAuditFamily m k, w A := (Finset.mul_sum _ _ _).symm
    _ = (k : ℝ) * T.expectedPay I Finset.univ := by rw [hsum]

lemma expectedDepth_le_card_rem {m k : ℕ} (I : MultitaskInstance m) (hI : I.Valid)
    (S : Finset (Fin m)) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      visited.card ≤ k → T.ValidAt (uniformAuditFamily m k) visited →
      T.expectedAuditCost I (fun _ => 1) S ≤ ((k - visited.card : ℕ) : ℝ)
  | ⟨.leaf _, _⟩, _, _, _ => by
      simp [AuditTree.expectedAuditCost]
  | ⟨.query i, ch⟩, visited, _, hval => by
      simp only [AuditTree.ValidAt] at hval
      have hins : (insert i visited).card ≤ k := (Finset.mem_filter.mp hval.2.1).2
      have hcard : (insert i visited).card = visited.card + 1 := Finset.card_insert_of_notMem hval.1
      have ih1 := expectedDepth_le_card_rem I hI S (ch true) (insert i visited) hins hval.2.2.1
      have ih0 := expectedDepth_le_card_rem I hI S (ch false) (insert i visited) hins hval.2.2.2
      have hprob := hI.succProb_bounds S i
      have hcast : (1 : ℝ) + ((k - (insert i visited).card : ℕ) : ℝ) =
          ((k - visited.card : ℕ) : ℝ) := by
        have hnat : 1 + (k - (insert i visited).card) = k - visited.card := by omega
        exact_mod_cast hnat
      simp only [AuditTree.expectedAuditCost]
      nlinarith
  | ⟨.chance n w, ch⟩, visited, hvk, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.expectedAuditCost]
      calc
        ∑ j, w j * AuditTree.expectedAuditCost I (fun _ => 1) S (ch j)
            ≤ ∑ j, w j * ((k - visited.card : ℕ) : ℝ) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left
                  (expectedDepth_le_card_rem I hI S (ch j) visited hvk (hval.2.2 j))
                  (hval.1 j)
        _ = (∑ j, w j) * ((k - visited.card : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = ((k - visited.card : ℕ) : ℝ) := by rw [hval.2.1, one_mul]

/-- Universal `PoSep_MinBudget(m, k) ≤ k` across all heterogeneous instances & adaptive trees. -/
theorem posep_minBudget_upper {m k : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (B : ℝ)
    (T : AuditTree m) (hTv : T.Valid (uniformAuditFamily m k)) (hTb : T.BoundedPay B)
    (hTic : TreeImplementsFullEffort I T) :
    sepMinBudgetOpt I ≤ (k : ℝ) * B := by
  have hm : 1 ≤ m := le_trans hk1 hkm
  have hB_nn : 0 ≤ B := by
    have hE_le : T.expectedPay I Finset.univ ≤ B :=
      expectedPay_le_bound hI Finset.univ B T ∅ hTv hTb
    have hE_nn : 0 ≤ T.expectedPay I ∅ :=
      expectedPay_nonneg hI ∅ T ∅ hTv hTb.nonnegPay
    have hshirk : 0 < I.shirkCost ∅ := by
      unfold MultitaskInstance.shirkCost
      simp only [Finset.sdiff_empty]
      exact Finset.sum_pos (fun i _ => hI.1 i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hic := hTic ∅
    linarith
  have hunc := uncertainty_principle I (uniformAuditFamily m k) (fun _ => 1) B T
    hI (fun _ => zero_le_one) hB_nn hTv hTb hTic
  have hdep := expectedDepth_le_card_rem I hI Finset.univ T ∅ (Nat.zero_le k) hTv
  simp only [Finset.card_empty, Nat.sub_zero] at hdep
  have hlhs : ∑ i : Fin m, (1 : ℝ) * I.c i / (I.p i - I.q i) = sepMinBudgetOpt I := by
    unfold sepMinBudgetOpt
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs] at hunc
  nlinarith

/-! ### 3. Asymptotic `PoSep > k - ε` Tightness, Universal Gap `≤ k`, & Fail-Fast Savings -/

lemma bernoulli_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_lower hx0 hx1 n
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
      rw [pow_succ]
      push_cast
      nlinarith

lemma pow_diff_ge_linear {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ∀ r : ℕ, r ≤ k → (r : ℝ) * p * (1 - p) ^ (k - 1) ≤ (1 - p) ^ (k - r) - (1 - p) ^ k
  | 0, _ => by simp
  | r + 1, hrk => by
      have ih := pow_diff_ge_linear hp0 hp1 k r (Nat.le_of_succ_le hrk)
      have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have h1p1 : 1 - p ≤ 1 := by linarith
      have hexp : k - r = (k - (r + 1)) + 1 := by omega
      have hstep : p * (1 - p) ^ (k - 1) ≤ (1 - p) ^ (k - (r + 1)) - (1 - p) ^ (k - r) := by
        rw [hexp, pow_succ]
        have hle : (1 - p) ^ (k - 1) ≤ (1 - p) ^ (k - (r + 1)) :=
          pow_le_pow_of_le_one h1p0 h1p1 (by omega)
        have hmul := mul_le_mul_of_nonneg_left hle hp0
        linarith
      push_cast
      linarith

/-- Asymptotic tightness `PoSep_MinPay(m, k) > k - ε` for every `1 ≤ k ≤ m`, `ε > 0`. -/
theorem posep_minPay_tight {m k : ℕ} {ε : ℝ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hε : 0 < ε) :
    ∃ (I : MultitaskInstance m) (C : NonAdaptiveContract m),
      I.Valid ∧ C.Valid (uniformAuditFamily m k) ∧
      C.ImplementsFullEffort I ∧ 0 < C.expectedPay I Finset.univ ∧
      ((k : ℝ) - ε) * C.expectedPay I Finset.univ < sepMinPayOpt I := by
  let δ : ℝ := min (1 / 2) (ε / ((k : ℝ) * (k : ℝ) + 1))
  have hden_pos : 0 < (k : ℝ) * (k : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / ((k : ℝ) * (k : ℝ) + 1) := min_le_right _ _
  let P : IdenticalParams := ⟨1, 1, 1 - δ⟩
  have hP : P.Valid := ⟨by norm_num, by linarith, by linarith, le_refl 1⟩
  rcases identical_minPay_attain hP hk1 hkm with ⟨C, hCv, _, hCic, hCpay⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkm))
  have hrho : P.rho = 1 - δ := by simp [P, IdenticalParams.rho]
  have h1rk_pos : 0 < 1 - P.rho ^ k := hP.one_sub_rho_pow_pos hk1
  have hCpay_pos : 0 < C.expectedPay (P.toMultitask m) Finset.univ := by
    rw [hCpay]
    exact div_pos (by simp only [P, mul_one]; exact hm_pos) h1rk_pos
  refine ⟨P.toMultitask m, C, hP.toMultitask_valid m, hCv, hCic, hCpay_pos, ?_⟩
  have hsep : sepMinPayOpt (P.toMultitask m) = (m : ℝ) / δ := by
    unfold sepMinPayOpt
    have hterm : ∀ i : Fin m, (P.toMultitask m).c i / (1 - (P.toMultitask m).rho i) = 1 / δ := by
      intro i
      simp only [IdenticalParams.toMultitask, MultitaskInstance.rho, P]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsep, hCpay]
  have hgeom : 1 - (1 - δ) ^ k = δ * ∑ j ∈ Finset.range k, (1 - δ) ^ j := by
    have h := geom_sum_mul (1 - δ) k
    linarith
  have hsum_lb : (k : ℝ) - (k : ℝ) * (k : ℝ) * δ ≤ ∑ j ∈ Finset.range k, (1 - δ) ^ j := by
    calc
      (k : ℝ) - (k : ℝ) * (k : ℝ) * δ
          ≤ ∑ j ∈ Finset.range k, (1 - (j : ℝ) * δ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one, ← Finset.sum_mul]
            have hle : ∑ j ∈ Finset.range k, (j : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
              calc
                ∑ j ∈ Finset.range k, (j : ℝ) ≤ ∑ _j ∈ Finset.range k, (k : ℝ) :=
                  Finset.sum_le_sum fun j hj => by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
                _ = (k : ℝ) * (k : ℝ) := by simp
            nlinarith
      _ ≤ ∑ j ∈ Finset.range k, (1 - δ) ^ j :=
          Finset.sum_le_sum fun j _ => bernoulli_lower (le_of_lt hδ_pos) (by linarith) j
  have hkk_lt : (k : ℝ) * (k : ℝ) * δ < ε := by
    have h1 : δ * ((k : ℝ) * (k : ℝ) + 1) ≤ ε := (le_div_iff₀ hden_pos).mp hδ_le_eps
    nlinarith
  have hratio : (k : ℝ) - ε < ∑ j ∈ Finset.range k, (1 - δ) ^ j := by linarith
  have h1rk_eq : 1 - P.rho ^ k = δ * ∑ j ∈ Finset.range k, (1 - δ) ^ j := by
    rw [hrho, hgeom]
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  have h1rk_ne : 1 - P.rho ^ k ≠ 0 := ne_of_gt h1rk_pos
  have hleft : ((k : ℝ) - ε) * ((m : ℝ) * P.c / (1 - P.rho ^ k)) =
      ((k : ℝ) - ε) * (m : ℝ) / (1 - P.rho ^ k) := by simp [P]; ring
  rw [hleft, div_lt_div_iff₀ h1rk_pos hδ_pos, h1rk_eq]
  have hmδ : 0 < (m : ℝ) * δ := mul_pos hm_pos hδ_pos
  nlinarith

/-- Asymptotic tightness `PoSep_MinBudget(m, k) > k - ε` via uniform `k`-audit OR contract. -/
theorem posep_minBudget_tight {m k : ℕ} {ε : ℝ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hε : 0 < ε) :
    ∃ (I : MultitaskInstance m) (B : ℝ) (C : NonAdaptiveContract m),
      I.Valid ∧ 0 < B ∧ C.Valid (uniformAuditFamily m k) ∧
      C.BoundedBy (uniformAuditFamily m k) B ∧ C.ImplementsFullEffort I ∧
      ((k : ℝ) - ε) * B < sepMinBudgetOpt I := by
  classical
  let p : ℝ := min (1 / 2) (ε / ((k : ℝ) * (k : ℝ) + 1))
  have hden_pos : 0 < (k : ℝ) * (k : ℝ) + 1 := by positivity
  have hp_pos : 0 < p := lt_min (by norm_num) (div_pos hε hden_pos)
  have hp_le_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_le_eps : p ≤ ε / ((k : ℝ) * (k : ℝ) + 1) := min_le_right _ _
  have h1p_pos : 0 < 1 - p := by linarith
  let P : IdenticalParams := ⟨1, p, 0⟩
  have hP : P.Valid := ⟨by norm_num, le_refl 0, hp_pos, by linarith⟩
  let I : MultitaskInstance m := P.toMultitask m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkm))
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have h1pk_pos : 0 < (1 - p) ^ (k - 1) := pow_pos h1p_pos (k - 1)
  let B : ℝ := (m : ℝ) / ((k : ℝ) * p * (1 - p) ^ (k - 1))
  have hB_pos : 0 < B := div_pos hm_pos (mul_pos (mul_pos hk_pos hp_pos) h1pk_pos)
  let N : ℝ := (Nat.choose m k : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  let C : NonAdaptiveContract m :=
    { μ := fun A => if A.card = k then 1 / N else 0
      t := fun _ Y => if Y = ∅ then 0 else B }
  have hfil : (uniformAuditFamily m k).filter (fun A => A.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext A
    simp only [Finset.mem_filter, uniformAuditFamily, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨le_of_eq h, h⟩⟩
  have hCval : C.Valid (uniformAuditFamily m k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A; simp only [C]; split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hN_pos)
      · exact le_refl 0
    · intro A hAF
      simp only [C]; split_ifs with hkA
      · exfalso; apply hAF
        simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rfl
    · simp only [C]
      rw [← Finset.sum_filter, hfil, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [N]
      rw [mul_one_div, div_self hN_ne]
    · intro _ _ Y _; simp only [C]; split_ifs
      · exact le_refl 0
      · exact le_of_lt hB_pos
  have hCb : C.BoundedBy (uniformAuditFamily m k) B := by
    intro _ _ Y _; simp only [C]; split_ifs
    · exact le_of_lt hB_pos
    · exact le_refl B
  have hobs0 : ∀ (S A : Finset (Fin m)), I.obsProb S A ∅ = (1 - p) ^ (A ∩ S).card := by
    intro S A
    unfold MultitaskInstance.obsProb
    have hsplit : A = (A ∩ S) ∪ (A \ S) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (A ∩ S) (A \ S) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    have h1 : ∏ i ∈ A ∩ S, (if i ∈ (∅ : Finset (Fin m)) then I.succProb S i else 1 - I.succProb S i) =
        (1 - p) ^ (A ∩ S).card := by
      have hc : ∀ i ∈ A ∩ S,
          (if i ∈ (∅ : Finset (Fin m)) then I.succProb S i else 1 - I.succProb S i) = 1 - p := by
        intro i hi
        simp [I, P, IdenticalParams.toMultitask, MultitaskInstance.succProb, (Finset.mem_inter.mp hi).2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have h2 : ∏ i ∈ A \ S, (if i ∈ (∅ : Finset (Fin m)) then I.succProb S i else 1 - I.succProb S i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp [I, P, IdenticalParams.toMultitask, MultitaskInstance.succProb, (Finset.mem_sdiff.mp hi).2]
    rw [h1, h2, mul_one]
  have hE : ∀ S : Finset (Fin m),
      C.expectedPay I S =
        (B / N) * ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          (1 - (1 - p) ^ (A ∩ S).card) := by
    intro S
    rw [nonAdaptive_expectedPay_eq_sum_F I S hCval]
    have hinner : ∀ A ∈ uniformAuditFamily m k,
        C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y =
        if A.card = k then (B / N) * (1 - (1 - p) ^ (A ∩ S).card) else 0 := by
      intro A _
      simp only [C]
      split_ifs with hkA
      · have hsumY : ∑ Y ∈ A.powerset, I.obsProb S A Y * (if Y = ∅ then 0 else B) =
            B * (1 - I.obsProb S A ∅) := by
          have hrew : ∀ Y ∈ A.powerset,
              I.obsProb S A Y * (if Y = ∅ then 0 else B) =
              B * I.obsProb S A Y - (if Y = ∅ then B * I.obsProb S A Y else 0) := by
            intro Y _; split_ifs <;> ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
              obsProb_sum_one]
          have h0 : ∑ Y ∈ A.powerset, (if Y = ∅ then B * I.obsProb S A Y else 0) =
              B * I.obsProb S A ∅ := by
            rw [Finset.sum_eq_single ∅]
            · simp
            · intro Y _ hne; simp [hne]
            · intro h; exact absurd (Finset.empty_mem_powerset A) h
          rw [h0]; ring
        rw [hsumY, hobs0 S A]
        ring
      · ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, hfil, ← Finset.mul_sum]
  have hCic : C.ImplementsFullEffort I := by
    intro S
    rw [hE Finset.univ, hE S, ← mul_sub, ← Finset.sum_sub_distrib]
    have hshirk : I.shirkCost S = ((Finset.univ \ S).card : ℝ) := by
      simp [I, P, IdenticalParams.toMultitask, MultitaskInstance.shirkCost]
    rw [hshirk]
    have hterm :
        (p * (1 - p) ^ (k - 1)) *
          ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ((A \ S).card : ℝ) ≤
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          ((1 - (1 - p) ^ (A ∩ Finset.univ).card) - (1 - (1 - p) ^ (A ∩ S).card)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hcardA : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hcard_split : (A ∩ S).card + (A \ S).card = k := by
        rw [Finset.card_inter_add_card_sdiff, hcardA]
      have hle : (A \ S).card ≤ k := by omega
      have hinter : (A ∩ S).card = k - (A \ S).card := by omega
      rw [Finset.inter_univ, hcardA, hinter]
      have hpd := pow_diff_ge_linear (le_of_lt hp_pos) (by linarith) k (A \ S).card hle
      linarith
    have hdc := sum_card_sdiff_powersetCard S hk1 hkm
    have hsum_eq :
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ((A \ S).card : ℝ) =
        ((Finset.univ \ S).card : ℝ) * (k : ℝ) * N / (m : ℝ) :=
      (eq_div_iff hm_ne).mpr hdc
    have hBN_nn : 0 ≤ B / N := div_nonneg (le_of_lt hB_pos) (le_of_lt hN_pos)
    have hmul := mul_le_mul_of_nonneg_left hterm hBN_nn
    rw [hsum_eq] at hmul
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    have h1pk_ne : (1 - p) ^ (k - 1) ≠ 0 := ne_of_gt h1pk_pos
    have hsimp : (B / N) * ((p * (1 - p) ^ (k - 1)) *
        (((Finset.univ \ S).card : ℝ) * (k : ℝ) * N / (m : ℝ))) =
        ((Finset.univ \ S).card : ℝ) := by
      simp only [B]
      field_simp [hN_ne, hm_ne, hk_ne, hp_ne, h1pk_ne]
    linarith
  refine ⟨I, B, C, hP.toMultitask_valid m, hB_pos, hCval, hCb, hCic, ?_⟩
  have hsep : sepMinBudgetOpt I = (m : ℝ) / p := by
    unfold sepMinBudgetOpt
    have ht : ∀ i : Fin m, I.c i / (I.p i - I.q i) = 1 / p := fun i => by
      simp [I, P, IdenticalParams.toMultitask]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsep]
  have hbern := bernoulli_lower (le_of_lt hp_pos) (by linarith) (k - 1)
  have hkk_lt : (k : ℝ) * (k : ℝ) * p < ε := by
    have h1 : p * ((k : ℝ) * (k : ℝ) + 1) ≤ ε := (le_div_iff₀ hden_pos).mp hp_le_eps
    nlinarith
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hgap : (k : ℝ) - ε < (k : ℝ) * (1 - p) ^ (k - 1) := by
    have h1 : (k : ℝ) * (1 - ((k - 1 : ℕ) : ℝ) * p) ≤ (k : ℝ) * (1 - p) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hbern (le_of_lt hk_pos)
    have h2 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) * (k : ℝ) * p := by
      have : 0 ≤ (k : ℝ) * p := mul_nonneg (le_of_lt hk_pos) (le_of_lt hp_pos)
      nlinarith
    linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have h1pk_ne : (1 - p) ^ (k - 1) ≠ 0 := ne_of_gt h1pk_pos
  have hmulB : (k : ℝ) * (1 - p) ^ (k - 1) * B = (m : ℝ) / p := by
    simp only [B]
    field_simp [hk_ne, hp_ne, h1pk_ne]
  rw [← hmulB]
  exact mul_lt_mul_of_pos_right hgap hB_pos

/-- Universal adaptivity-gap upper bound `B_na(k) ≤ k · B_ad(k)` (`MainTheorem1Spec (1c)`). -/
theorem adaptivity_gap_universal_upper {m k : ℕ} {I : MultitaskInstance m} {B : ℝ}
    (hI : I.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (_hB : 0 < B)
    (had : ∃ T : AuditTree m, T.Valid (uniformAuditFamily m k) ∧ T.BoundedPay B ∧
      TreeImplementsFullEffort I T) :
    ∃ C : NonAdaptiveContract m,
      C.Valid (uniformAuditFamily m k) ∧ C.BoundedBy (uniformAuditFamily m k) ((k : ℝ) * B) ∧
      C.ImplementsFullEffort I := by
  rcases had with ⟨T, hTv, hTb, hTic⟩
  have hle : sepMinBudgetOpt I ≤ (k : ℝ) * B :=
    posep_minBudget_upper hI hk1 hkm B T hTv hTb hTic
  rcases separable_minBudget_attain hI hk1 hkm with ⟨Cs, hCsv, hCsb, hCsic⟩
  let C : NonAdaptiveContract m :=
    { μ := Cs.μ
      t := Cs.totalTransfer }
  refine ⟨C, ⟨hCsv.1, hCsv.2.1, hCsv.2.2.1, ?_⟩, ?_, ?_⟩
  · intro A hA Y _
    simp only [C]
    unfold SeparableAuditContract.totalTransfer
    refine Finset.sum_nonneg fun i hi => ?_
    split_ifs
    · exact hCsv.2.2.2 A hA i hi true
    · exact hCsv.2.2.2 A hA i hi false
  · intro A hA Y hY
    exact le_trans (hCsb A hA Y hY) hle
  · intro S
    exact hCsic S

/-- Sequential fail-fast AoN tree along task list `l`, paying `pay` iff all succeed and `0` on
    the first observed failure. -/
def failFastListTree {m : ℕ} : List (Fin m) → ℝ → AuditTree m
  | [], pay => AuditTree.leaf pay
  | i :: rest, pay => AuditTree.query i (failFastListTree rest pay) (AuditTree.leaf 0)

lemma failFastListTree_validAt {m : ℕ} {F : Finset (Finset (Fin m))}
    (hF : IsDownwardClosed F) (pay : ℝ) :
    ∀ (l : List (Fin m)) (visited : Finset (Fin m)),
      l.Nodup → (∀ x ∈ l, x ∉ visited) → visited ∪ l.toFinset ∈ F →
      (failFastListTree l pay).ValidAt F visited
  | [], _, _, _, _ => by simp [failFastListTree, AuditTree.leaf, AuditTree.ValidAt]
  | i :: rest, visited, hnd, hdisj, hmem => by
      rw [List.nodup_cons] at hnd
      have hi_vis : i ∉ visited := hdisj i (by simp)
      have hsub : insert i visited ⊆ visited ∪ (i :: rest).toFinset := by
        intro x hx
        simp only [Finset.mem_insert] at hx
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        tauto
      have hins_mem : insert i visited ∈ F := hF.2 _ hmem _ hsub
      have hunion : insert i visited ∪ rest.toFinset = visited ∪ (i :: rest).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      have hdisj' : ∀ x ∈ rest, x ∉ insert i visited := by
        intro x hx hxins
        simp only [Finset.mem_insert] at hxins
        rcases hxins with rfl | hxv
        · exact hnd.1 hx
        · exact hdisj x (by simp [hx]) hxv
      simp only [failFastListTree, AuditTree.query, AuditTree.leaf, AuditTree.ValidAt,
        Bool.cond_true, Bool.cond_false]
      exact ⟨hi_vis, hins_mem,
        failFastListTree_validAt hF pay rest (insert i visited) hnd.2 hdisj' (hunion ▸ hmem),
        trivial⟩

lemma failFastListTree_nonnegPay {m : ℕ} {pay : ℝ} (hp : 0 ≤ pay) :
    ∀ l : List (Fin m), (failFastListTree l pay).NonnegPay
  | [] => hp
  | _ :: rest => by
      simp only [failFastListTree, AuditTree.query, AuditTree.leaf, AuditTree.NonnegPay,
        Bool.cond_true, Bool.cond_false]
      exact ⟨failFastListTree_nonnegPay hp rest, le_refl 0⟩

lemma failFastListTree_expectedPay {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m))
    (pay : ℝ) :
    ∀ l : List (Fin m), l.Nodup →
      (failFastListTree l pay).expectedPay I S = (∏ i ∈ l.toFinset, I.succProb S i) * pay
  | [], _ => by simp [failFastListTree, AuditTree.leaf, AuditTree.expectedPay]
  | i :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      have hi_rest : i ∉ rest.toFinset := by simpa using hnd.1
      simp only [failFastListTree, AuditTree.query, AuditTree.leaf, AuditTree.expectedPay,
        Bool.cond_true, Bool.cond_false, mul_zero, add_zero]
      rw [failFastListTree_expectedPay I S pay rest hnd.2, List.toFinset_cons,
          Finset.prod_insert hi_rest, mul_assoc]

lemma failFastListTree_expectedAuditCost_identical {m : ℕ} (P : IdenticalParams) (v pay : ℝ) :
    ∀ l : List (Fin m),
      (failFastListTree l pay).expectedAuditCost (P.toMultitask m) (fun _ => v) Finset.univ =
        v * ∑ r ∈ Finset.range l.length, P.p ^ r
  | [] => by simp [failFastListTree, AuditTree.leaf, AuditTree.expectedAuditCost]
  | _ :: rest => by
      simp only [failFastListTree, AuditTree.query, AuditTree.leaf, AuditTree.expectedAuditCost,
        Bool.cond_true, Bool.cond_false, mul_zero, add_zero, MultitaskInstance.succProb,
        Finset.mem_univ, ↓reduceIte, List.length_cons]
      rw [failFastListTree_expectedAuditCost_identical P v pay rest, Finset.sum_range_succ']
      simp only [IdenticalParams.toMultitask, pow_zero, pow_succ', ← Finset.mul_sum]
      ring

/-- **Main Theorem (1c) Fail-Fast Savings:** Preserves identical optimal `Min-Pay`
    `mc / (1 - ρ^k)` while cutting verification cost to `v ∑_{r < k} p^r` (valid incl. `p = 1`). -/
theorem failFast_aon_savings {m k : ℕ} {P : IdenticalParams} {v : ℝ}
    (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (_hv : 0 ≤ v) :
    ∃ T : AuditTree m,
      T.Valid (uniformAuditFamily m k) ∧ T.NonnegPay ∧
      TreeImplementsFullEffort (P.toMultitask m) T ∧
      T.expectedPay (P.toMultitask m) Finset.univ = (m : ℝ) * P.c / (1 - P.rho ^ k) ∧
      T.expectedAuditCost (P.toMultitask m) (fun _ => v) Finset.univ =
        v * ∑ r ∈ Finset.range k, P.p ^ r := by
  classical
  let Fk := Finset.powersetCard k (Finset.univ : Finset (Fin m))
  let N : ℝ := (Nat.choose m k : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hcard_Fk : Fk.card = Nat.choose m k := by
    simp [Fk, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkm))
  have hden_pos : 0 < 1 - P.rho ^ k := hP.one_sub_rho_pow_pos hk1
  have hpk_pos : 0 < P.p ^ k := pow_pos hP.p_pos k
  have hpk_ne : P.p ^ k ≠ 0 := ne_of_gt hpk_pos
  let W : ℝ := (m : ℝ) * P.c / (1 - P.rho ^ k)
  let pay : ℝ := W / P.p ^ k
  have hpay_nn : 0 ≤ pay :=
    div_nonneg (div_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hP.1)) (le_of_lt hden_pos))
      (le_of_lt hpk_pos)
  let e : Fin Fk.card ≃ Fk := (Fk.equivFin).symm
  let w : Fin Fk.card → ℝ := fun _ => 1 / N
  let br : Fin Fk.card → AuditTree m := fun j => failFastListTree (e j).1.toList pay
  let T : AuditTree m := AuditTree.chance Fk.card w br
  have hsum_w : ∑ _j : Fin Fk.card, (1 / N) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_Fk]
    simp only [N]
    rw [mul_one_div, div_self hN_ne]
  have hT_pay : ∀ S : Finset (Fin m),
      T.expectedPay (P.toMultitask m) S =
        (W / N) * ∑ A ∈ Fk, P.rho ^ (A \ S).card := by
    intro S
    simp only [T, AuditTree.chance, AuditTree.expectedPay]
    have hbr : ∀ j : Fin Fk.card,
        w j * (br j).expectedPay (P.toMultitask m) S =
          (W / N) * P.rho ^ ((e j).1 \ S).card := by
      intro j
      simp only [w, br]
      rw [failFastListTree_expectedPay (P.toMultitask m) S pay (e j).1.toList (Finset.nodup_toList _),
          Finset.toList_toFinset]
      have hcardA : (e j).1.card = k := (Finset.mem_powersetCard.mp (e j).2).2
      have hprod : ∏ i ∈ (e j).1, (P.toMultitask m).succProb S i =
          P.p ^ k * P.rho ^ ((e j).1 \ S).card := by
        have hsplit : (e j).1 = ((e j).1 ∩ S) ∪ ((e j).1 \ S) := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint ((e j).1 ∩ S) ((e j).1 \ S) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
        conv_lhs => rw [hsplit, Finset.prod_union hdisj]
        have h1 : ∏ i ∈ (e j).1 ∩ S, (P.toMultitask m).succProb S i = P.p ^ ((e j).1 ∩ S).card := by
          have hc : ∀ i ∈ (e j).1 ∩ S, (P.toMultitask m).succProb S i = P.p := fun i hi => by
            simp [IdenticalParams.toMultitask, MultitaskInstance.succProb, (Finset.mem_inter.mp hi).2]
          rw [Finset.prod_congr rfl hc, Finset.prod_const]
        have h2 : ∏ i ∈ (e j).1 \ S, (P.toMultitask m).succProb S i =
            P.p ^ ((e j).1 \ S).card * P.rho ^ ((e j).1 \ S).card := by
          have hc : ∀ i ∈ (e j).1 \ S, (P.toMultitask m).succProb S i = P.p * P.rho := fun i hi => by
            have hq : P.q = P.p * P.rho := by
              unfold IdenticalParams.rho
              have hpne : P.p ≠ 0 := ne_of_gt hP.p_pos
              field_simp [hpne]
            simp [IdenticalParams.toMultitask, MultitaskInstance.succProb, (Finset.mem_sdiff.mp hi).2, hq]
          rw [Finset.prod_congr rfl hc, Finset.prod_const, mul_pow]
        rw [h1, h2, ← mul_assoc, ← pow_add, Finset.card_inter_add_card_sdiff, hcardA]
      rw [hprod]
      simp only [pay]
      field_simp [hpk_ne, hN_ne]
    simp_rw [hbr]
    rw [Equiv.sum_comp e (fun A : Fk => (W / N) * P.rho ^ (A.1 \ S).card),
        Finset.sum_coe_sort Fk (fun A => (W / N) * P.rho ^ (A \ S).card),
        ← Finset.mul_sum]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [T, AuditTree.Valid, AuditTree.chance, AuditTree.ValidAt]
    refine ⟨fun _ => div_nonneg zero_le_one (le_of_lt hN_pos), hsum_w, fun j => ?_⟩
    refine failFastListTree_validAt (uniformAuditFamily_downwardClosed m k) pay
      (e j).1.toList ∅ (Finset.nodup_toList _) (by simp) ?_
    simp only [Finset.empty_union, Finset.toList_toFinset, uniformAuditFamily,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_of_eq (Finset.mem_powersetCard.mp (e j).2).2
  · simp only [T, AuditTree.chance, AuditTree.NonnegPay]
    intro j
    exact failFastListTree_nonnegPay hpay_nn _
  · intro S
    rw [hT_pay Finset.univ, hT_pay S]
    have hU : (W / N) * ∑ A ∈ Fk, P.rho ^ (A \ Finset.univ).card = W := by
      have h0 : ∀ A ∈ Fk, P.rho ^ (A \ Finset.univ).card = 1 := fun A _ => by
        have hs : A \ Finset.univ = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ A)
        rw [hs, Finset.card_empty, pow_zero]
      rw [Finset.sum_congr rfl h0, Finset.sum_const, hcard_Fk, nsmul_eq_mul, mul_one]
      exact div_mul_cancel₀ W hN_ne
    have hdiff : W - (W / N) * ∑ A ∈ Fk, P.rho ^ (A \ S).card =
        (W / N) * ∑ A ∈ Fk, (1 - P.rho ^ (A \ S).card) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_Fk, nsmul_eq_mul, mul_one, mul_sub]
      congr 1
      exact (div_mul_cancel₀ W hN_ne).symm
    rw [hU, hdiff]
    have hchord :
        ((1 - P.rho ^ k) / (k : ℝ)) * ∑ A ∈ Fk, ((A \ S).card : ℝ) ≤
        ∑ A ∈ Fk, (1 - P.rho ^ (A \ S).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hcardA : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hle : (A \ S).card ≤ k := hcardA ▸ Finset.card_le_card Finset.sdiff_subset
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
      have hc := chord_one_sub_pow hle hP.rho_nonneg (le_of_lt hP.rho_lt_one)
      have hdiv := (div_le_iff₀ hk_pos).mpr
        (by linarith : ((A \ S).card : ℝ) * (1 - P.rho ^ k) ≤ (1 - P.rho ^ (A \ S).card) * (k : ℝ))
      linarith [show ((1 - P.rho ^ k) / (k : ℝ)) * ((A \ S).card : ℝ) =
        ((A \ S).card : ℝ) * (1 - P.rho ^ k) / (k : ℝ) by ring]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1))
    have hden_ne : 1 - P.rho ^ k ≠ 0 := ne_of_gt hden_pos
    have hsum_eq : ∑ A ∈ Fk, ((A \ S).card : ℝ) =
        ((Finset.univ \ S).card : ℝ) * (k : ℝ) * N / (m : ℝ) :=
      (eq_div_iff hm_ne).mpr (sum_card_sdiff_powersetCard S hk1 hkm)
    have hWN_nn : 0 ≤ W / N :=
      div_nonneg (div_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hP.1)) (le_of_lt hden_pos))
        (le_of_lt hN_pos)
    have hmul := mul_le_mul_of_nonneg_left hchord hWN_nn
    rw [hsum_eq] at hmul
    have hshirk : (P.toMultitask m).shirkCost S = ((Finset.univ \ S).card : ℝ) * P.c := by
      simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
    rw [hshirk]
    have hsimp : (W / N) * (((1 - P.rho ^ k) / (k : ℝ)) *
        (((Finset.univ \ S).card : ℝ) * (k : ℝ) * N / (m : ℝ))) =
        ((Finset.univ \ S).card : ℝ) * P.c := by
      simp only [W]
      field_simp [hN_ne, hden_ne, hk_ne, hm_ne]
    linarith
  · rw [hT_pay Finset.univ]
    have h0 : ∀ A ∈ Fk, P.rho ^ (A \ Finset.univ).card = 1 := fun A _ => by
      have hs : A \ Finset.univ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ A)
      rw [hs, Finset.card_empty, pow_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const, hcard_Fk, nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ W hN_ne
  · simp only [T, AuditTree.chance, AuditTree.expectedAuditCost]
    have hbr : ∀ j : Fin Fk.card,
        w j * (br j).expectedAuditCost (P.toMultitask m) (fun _ => v) Finset.univ =
          (1 / N) * (v * ∑ r ∈ Finset.range k, P.p ^ r) := by
      intro j
      simp only [w, br]
      rw [failFastListTree_expectedAuditCost_identical P v pay (e j).1.toList]
      have hlen : (e j).1.toList.length = k := by
        rw [Finset.length_toList]
        exact (Finset.mem_powersetCard.mp (e j).2).2
      rw [hlen]
    simp_rw [hbr, ← Finset.sum_mul, hsum_w, one_mul]

/-- **FoundationSpec (F5):** Classical Mitten (1960) / Simon–Kadane (1975) adjacent-swap rule
    for sequential fail-fast AoN screening. -/
theorem mitten_adjacent_swap {m : ℕ} (I : MultitaskInstance m) (v : Fin m → ℝ)
    (i j : Fin m) (pre suf : List (Fin m)) (hI : I.Valid)
    (hswap : v i * (1 - I.p j) ≤ v j * (1 - I.p i)) :
    failFastSeqCost I v (pre ++ [i, j] ++ suf) ≤ failFastSeqCost I v (pre ++ [j, i] ++ suf) := by
  induction pre with
  | nil =>
      simp only [List.nil_append, List.cons_append, failFastSeqCost]
      linarith
  | cons x rest ih =>
      simp only [List.cons_append, failFastSeqCost]
      have hpx : 0 ≤ I.p x := le_of_lt (hI.p_pos x)
      nlinarith

end AuditedMultitask

end
