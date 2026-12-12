module

public import AuditedMultitask.Statement
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 1: Core Adaptive Tree Calculus, Min-Pay Collapse (Thm 1a), and Uncertainty Principle (Thm 2a)

Proves:
- `FoundationSpec (F1)` (`obsProb` nonnegativity and normalization).
- `FoundationSpec (F2)` (exact embedding of every `NonAdaptiveContract` into `AuditTree`).
- `MainTheorem1Spec (1a)` (universal adaptive-to-non-adaptive `Min-Pay` collapse to `MinPayLP` & AoN).
- `MainTheorem2Spec (2a)` (universal Budget–Verification Uncertainty Principle, exact 1-task
  spot-audit tightness, and finite-`B` Stackelberg equilibrium attainment via compactness of
  the finite extremal-tree polytope).
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Basic Validity Lemmas & Observation Probability Normalization (`F1`) -/

lemma MultitaskInstance.Valid.p_pos {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (i : Fin m) : 0 < I.p i :=
  lt_of_le_of_lt (hI.2.1 i) (hI.2.2.1 i)

lemma MultitaskInstance.Valid.p_sub_q_pos {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (i : Fin m) : 0 < I.p i - I.q i :=
  sub_pos.mpr (hI.2.2.1 i)

lemma MultitaskInstance.Valid.rho_nonneg {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (i : Fin m) : 0 ≤ I.rho i :=
  div_nonneg (hI.2.1 i) (le_of_lt (hI.p_pos i))

lemma MultitaskInstance.Valid.rho_lt_one {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (i : Fin m) : I.rho i < 1 :=
  (div_lt_one (hI.p_pos i)).mpr (hI.2.2.1 i)

lemma MultitaskInstance.Valid.q_eq_p_mul_rho {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (i : Fin m) : I.q i = I.p i * I.rho i := by
  unfold MultitaskInstance.rho
  have hp : I.p i ≠ 0 := ne_of_gt (hI.p_pos i)
  field_simp [hp]

lemma MultitaskInstance.Valid.one_sub_q_ge_mul_rho {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (i : Fin m) : (1 - I.p i) * I.rho i ≤ 1 - I.q i := by
  have h1 : 0 ≤ 1 - I.p i := sub_nonneg.mpr (hI.2.2.2 i)
  have h2 : I.rho i ≤ 1 := le_of_lt (hI.rho_lt_one i)
  have h3 : (1 - I.p i) * I.rho i ≤ 1 - I.p i := mul_le_of_le_one_right h1 h2
  have h4 : 1 - I.p i ≤ 1 - I.q i := by linarith [hI.2.2.1 i]
  exact le_trans h3 h4

lemma MultitaskInstance.Valid.succProb_bounds {m : ℕ} {I : MultitaskInstance m}
    (hI : I.Valid) (S : Finset (Fin m)) (i : Fin m) :
    0 ≤ I.succProb S i ∧ I.succProb S i ≤ 1 := by
  unfold MultitaskInstance.succProb
  split_ifs
  · exact ⟨le_of_lt (hI.p_pos i), hI.2.2.2 i⟩
  · exact ⟨hI.2.1 i, le_trans (le_of_lt (hI.2.2.1 i)) (hI.2.2.2 i)⟩

lemma IsDownwardClosed.empty_mem {m : ℕ} {F : Finset (Finset (Fin m))}
    (hF : IsDownwardClosed F) : (∅ : Finset (Fin m)) ∈ F := by
  rcases hF.1 with ⟨A, hA⟩
  exact hF.2 A hA ∅ (Finset.empty_subset A)

lemma uniformAuditFamily_downwardClosed (m k : ℕ) :
    IsDownwardClosed (uniformAuditFamily m k) := by
  refine ⟨⟨∅, ?_⟩, ?_⟩
  · simp [uniformAuditFamily]
  · intro A hA B hBA
    simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact le_trans (Finset.card_le_card hBA) hA

lemma budgetAuditFamily_downwardClosed {m : ℕ} (v : Fin m → ℕ) (V : ℕ) :
    IsDownwardClosed (budgetAuditFamily v V) := by
  refine ⟨⟨∅, ?_⟩, ?_⟩
  · simp [budgetAuditFamily]
  · intro A hA B hBA
    simp only [budgetAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact le_trans (Finset.sum_le_sum_of_subset hBA) hA

theorem obsProb_nonneg {m : ℕ} {I : MultitaskInstance m} (hI : I.Valid)
    (S A Y : Finset (Fin m)) : 0 ≤ I.obsProb S A Y := by
  unfold MultitaskInstance.obsProb
  refine Finset.prod_nonneg ?_
  intro i _
  have hb := hI.succProb_bounds S i
  split_ifs
  · exact hb.1
  · linarith

theorem obsProb_sum_one {m : ℕ} (I : MultitaskInstance m) (S A : Finset (Fin m)) :
    ∑ Y ∈ A.powerset, I.obsProb S A Y = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [MultitaskInstance.obsProb]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ Y ∈ s.powerset, I.obsProb S (insert a s) Y =
          (1 - I.succProb S a) * ∑ Y ∈ s.powerset, I.obsProb S s Y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro Y hY
        have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
        unfold MultitaskInstance.obsProb
        rw [Finset.prod_insert ha]
        simp only [haY, ↓reduceIte]
      have h2 : ∑ Y ∈ s.powerset.image (insert a), I.obsProb S (insert a s) Y =
          I.succProb S a * ∑ Y ∈ s.powerset, I.obsProb S s Y := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl ?_
          intro Y hY
          unfold MultitaskInstance.obsProb
          rw [Finset.prod_insert ha]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl ?_
          intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [hia]
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have h1a : a ∉ Y₁ := fun h => ha (Finset.mem_powerset.mp hY₁ h)
          have h2a : a ∉ Y₂ := fun h => ha (Finset.mem_powerset.mp hY₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert h1a, Finset.erase_insert h2a] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro Y hY hY'
      rcases Finset.mem_image.mp hY' with ⟨Y', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hY (Finset.mem_insert_self a Y'))

/-! ### 2. Exact Embedding of Every Non-Adaptive Contract into `AuditTree` (`F2`) -/

/-- Deterministically query tasks in list `l`, accumulating observed successes in `acc`,
    and pay `pay acc` at each leaf. -/
def listToAuditTree {m : ℕ} :
    List (Fin m) → Finset (Fin m) → (Finset (Fin m) → ℝ) → AuditTree m
  | [], acc, pay => .leaf (pay acc)
  | i :: rest, acc, pay =>
      .query i (listToAuditTree rest (insert i acc) pay) (listToAuditTree rest acc pay)

lemma listToAuditTree_validAt {m : ℕ} {F : Finset (Finset (Fin m))}
    (hF : IsDownwardClosed F) (pay : Finset (Fin m) → ℝ) :
    ∀ (l : List (Fin m)) (visited acc : Finset (Fin m)),
      l.Nodup → (∀ x ∈ l, x ∉ visited) → visited ∪ l.toFinset ∈ F →
      (listToAuditTree l acc pay).ValidAt F visited
  | [], visited, acc, _, _, _ => by
      simp [listToAuditTree, AuditTree.leaf, AuditTree.ValidAt]
  | i :: rest, visited, acc, hnd, hdisj, hmem => by
      rw [List.nodup_cons] at hnd
      have hi_vis : i ∉ visited := hdisj i (by simp)
      have hsub : insert i visited ⊆ visited ∪ (i :: rest).toFinset := by
        intro x hx
        simp only [Finset.mem_insert] at hx
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        rcases hx with rfl | hx
        · right; left; rfl
        · left; exact hx
      have hins_mem : insert i visited ∈ F := hF.2 _ hmem _ hsub
      have hunion : insert i visited ∪ rest.toFinset = visited ∪ (i :: rest).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      have hdisj' : ∀ x ∈ rest, x ∉ insert i visited := by
        intro x hx hxins
        simp only [Finset.mem_insert] at hxins
        rcases hxins with rfl | hxv
        · exact hnd.1 hx
        · exact hdisj x (by simp [hx]) hxv
      simp only [listToAuditTree, AuditTree.query, AuditTree.ValidAt, Bool.cond_true, Bool.cond_false]
      refine ⟨hi_vis, hins_mem, ?_, ?_⟩
      · exact listToAuditTree_validAt hF pay rest (insert i visited) (insert i acc)
          hnd.2 hdisj' (hunion ▸ hmem)
      · exact listToAuditTree_validAt hF pay rest (insert i visited) acc
          hnd.2 hdisj' (hunion ▸ hmem)

lemma listToAuditTree_expectedPay {m : ℕ} (I : MultitaskInstance m) (S : Finset (Fin m))
    (pay : Finset (Fin m) → ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      l.Nodup → (∀ x ∈ l, x ∉ acc) →
      (listToAuditTree l acc pay).expectedPay I S =
        ∑ Y ∈ l.toFinset.powerset, I.obsProb S l.toFinset Y * pay (Y ∪ acc)
  | [], acc, _, _ => by
      simp [listToAuditTree, AuditTree.leaf, AuditTree.expectedPay, MultitaskInstance.obsProb]
  | i :: rest, acc, hnd, hdisj => by
      classical
      rw [List.nodup_cons] at hnd
      have hi_rest : i ∉ rest.toFinset := by simpa using hnd.1
      have hdisj1 : ∀ x ∈ rest, x ∉ insert i acc := by
        intro x hx hxins
        simp only [Finset.mem_insert] at hxins
        rcases hxins with rfl | hxa
        · exact hnd.1 hx
        · exact hdisj x (by simp [hx]) hxa
      have hdisj0 : ∀ x ∈ rest, x ∉ acc := fun x hx => hdisj x (by simp [hx])
      simp only [listToAuditTree, AuditTree.query, AuditTree.expectedPay, Bool.cond_true, Bool.cond_false]
      rw [listToAuditTree_expectedPay I S pay rest (insert i acc) hnd.2 hdisj1,
          listToAuditTree_expectedPay I S pay rest acc hnd.2 hdisj0]
      rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union]
      · have hFalse : ∑ Y ∈ rest.toFinset.powerset,
            I.obsProb S (insert i rest.toFinset) Y * pay (Y ∪ acc) =
            (1 - I.succProb S i) *
              ∑ Y ∈ rest.toFinset.powerset, I.obsProb S rest.toFinset Y * pay (Y ∪ acc) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro Y hY
          have hiY : i ∉ Y := fun h => hi_rest (Finset.mem_powerset.mp hY h)
          unfold MultitaskInstance.obsProb
          rw [Finset.prod_insert hi_rest]
          simp only [hiY, ↓reduceIte]
          ring
        have hTrue : ∑ Y ∈ rest.toFinset.powerset.image (insert i),
            I.obsProb S (insert i rest.toFinset) Y * pay (Y ∪ acc) =
            I.succProb S i *
              ∑ Y ∈ rest.toFinset.powerset,
                I.obsProb S rest.toFinset Y * pay (Y ∪ insert i acc) := by
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl ?_
            intro Y hY
            have hU : insert i Y ∪ acc = Y ∪ insert i acc := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
            unfold MultitaskInstance.obsProb
            rw [Finset.prod_insert hi_rest, hU]
            simp only [Finset.mem_insert_self, ↓reduceIte]
            have hprod : ∏ x ∈ rest.toFinset,
                (if x ∈ insert i Y then I.succProb S x else 1 - I.succProb S x) =
                ∏ x ∈ rest.toFinset,
                  (if x ∈ Y then I.succProb S x else 1 - I.succProb S x) := by
              refine Finset.prod_congr rfl ?_
              intro x hx
              have hxi : x ≠ i := fun h => hi_rest (h ▸ hx)
              simp [hxi]
            rw [hprod]; ring
          · intro Y₁ hY₁ Y₂ hY₂ heq
            have h1i : i ∉ Y₁ := fun h => hi_rest (Finset.mem_powerset.mp hY₁ h)
            have h2i : i ∉ Y₂ := fun h => hi_rest (Finset.mem_powerset.mp hY₂ h)
            have := congrArg (fun t => t.erase i) heq
            simpa [Finset.erase_insert h1i, Finset.erase_insert h2i] using this
        rw [hFalse, hTrue]; ring
      · rw [Finset.disjoint_left]
        intro Y hY hY'
        rcases Finset.mem_image.mp hY' with ⟨Y', _, rfl⟩
        exact hi_rest (Finset.mem_powerset.mp hY (Finset.mem_insert_self i Y'))

lemma listToAuditTree_expectedAuditCost {m : ℕ} (I : MultitaskInstance m)
    (v : Fin m → ℝ) (S : Finset (Fin m)) (pay : Finset (Fin m) → ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)), l.Nodup →
      (listToAuditTree l acc pay).expectedAuditCost I v S = ∑ i ∈ l.toFinset, v i
  | [], acc, _ => by
      simp [listToAuditTree, AuditTree.leaf, AuditTree.expectedAuditCost]
  | i :: rest, acc, hnd => by
      rw [List.nodup_cons] at hnd
      have hi_rest : i ∉ rest.toFinset := by simpa using hnd.1
      simp only [listToAuditTree, AuditTree.query, AuditTree.expectedAuditCost,
        Bool.cond_true, Bool.cond_false]
      rw [listToAuditTree_expectedAuditCost I v S pay rest (insert i acc) hnd.2,
          listToAuditTree_expectedAuditCost I v S pay rest acc hnd.2,
          List.toFinset_cons, Finset.sum_insert hi_rest]
      ring

lemma listToAuditTree_nonnegPay {m : ℕ} (pay : Finset (Fin m) → ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      (∀ Y, Y ⊆ acc ∪ l.toFinset → acc ⊆ Y → 0 ≤ pay Y) →
      (listToAuditTree l acc pay).NonnegPay
  | [], acc, hpay => by
      simp only [listToAuditTree, AuditTree.leaf, AuditTree.NonnegPay]
      exact hpay acc (by simp) (Finset.Subset.refl _)
  | i :: rest, acc, hpay => by
      simp only [listToAuditTree, AuditTree.query, AuditTree.NonnegPay,
        Bool.cond_true, Bool.cond_false]
      constructor
      · refine listToAuditTree_nonnegPay pay rest (insert i acc) ?_
        intro Y hY1 hY2
        refine hpay Y ?_ (Finset.Subset.trans (Finset.subset_insert i acc) hY2)
        intro x hx
        have := hY1 hx
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at this ⊢
        tauto
      · refine listToAuditTree_nonnegPay pay rest acc ?_
        intro Y hY1 hY2
        refine hpay Y ?_ hY2
        intro x hx
        have := hY1 hx
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
        tauto

lemma listToAuditTree_boundedPay {m : ℕ} (B : ℝ) (pay : Finset (Fin m) → ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      (∀ Y, Y ⊆ acc ∪ l.toFinset → acc ⊆ Y → 0 ≤ pay Y ∧ pay Y ≤ B) →
      (listToAuditTree l acc pay).BoundedPay B
  | [], acc, hpay => by
      simp only [listToAuditTree, AuditTree.leaf, AuditTree.BoundedPay]
      exact hpay acc (by simp) (Finset.Subset.refl _)
  | i :: rest, acc, hpay => by
      simp only [listToAuditTree, AuditTree.query, AuditTree.BoundedPay,
        Bool.cond_true, Bool.cond_false]
      constructor
      · refine listToAuditTree_boundedPay B pay rest (insert i acc) ?_
        intro Y hY1 hY2
        refine hpay Y ?_ (Finset.Subset.trans (Finset.subset_insert i acc) hY2)
        intro x hx
        have := hY1 hx
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at this ⊢
        tauto
      · refine listToAuditTree_boundedPay B pay rest acc ?_
        intro Y hY1 hY2
        refine hpay Y ?_ hY2
        intro x hx
        have := hY1 hx
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at this ⊢
        tauto

lemma nonAdaptive_expectedPay_eq_sum_F {m : ℕ} {F : Finset (Finset (Fin m))}
    (I : MultitaskInstance m) (S : Finset (Fin m)) {C : NonAdaptiveContract m}
    (hC : C.Valid F) :
    C.expectedPay I S =
      ∑ A ∈ F, C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y := by
  unfold NonAdaptiveContract.expectedPay
  symm
  refine Finset.sum_subset (Finset.subset_univ F) ?_
  intro A _ hAF
  rw [hC.2.1 A hAF, zero_mul]

lemma nonAdaptive_expectedAuditCost_eq_sum_F {m : ℕ} {F : Finset (Finset (Fin m))}
    (v : Fin m → ℝ) {C : NonAdaptiveContract m} (hC : C.Valid F) :
    C.expectedAuditCost v = ∑ A ∈ F, C.μ A * ∑ i ∈ A, v i := by
  unfold NonAdaptiveContract.expectedAuditCost
  symm
  refine Finset.sum_subset (Finset.subset_univ F) ?_
  intro A _ hAF
  rw [hC.2.1 A hAF, zero_mul]

theorem nonAdaptive_to_auditTree {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (v : Fin m → ℝ) (C : NonAdaptiveContract m)
    (_hI : I.Valid) (hF : IsDownwardClosed F) (hC : C.Valid F) :
    ∃ T : AuditTree m,
      T.Valid F ∧ T.NonnegPay ∧
      (∀ B, C.BoundedBy F B → T.BoundedPay B) ∧
      (∀ S, T.expectedPay I S = C.expectedPay I S) ∧
      T.expectedAuditCost I v Finset.univ = C.expectedAuditCost v := by
  classical
  let e : Fin F.card ≃ F := (F.equivFin).symm
  let w : Fin F.card → ℝ := fun j => C.μ (e j).1
  let br : Fin F.card → AuditTree m := fun j =>
    listToAuditTree (e j).1.toList ∅ (C.t (e j).1)
  refine ⟨AuditTree.chance F.card w br, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [AuditTree.Valid, AuditTree.chance, AuditTree.ValidAt]
    refine ⟨fun j => hC.1 (e j).1, ?_, ?_⟩
    · calc
        ∑ j : Fin F.card, C.μ (e j).1
            = ∑ A : F, C.μ A.1 := Equiv.sum_comp e (fun A : F => C.μ A.1)
        _ = ∑ A ∈ F, C.μ A := Finset.sum_coe_sort F (fun A => C.μ A)
        _ = 1 := hC.2.2.1
    · intro j
      refine listToAuditTree_validAt hF (C.t (e j).1) (e j).1.toList ∅ ∅
        (Finset.nodup_toList _) (by simp) ?_
      simp [Finset.toList_toFinset]
  · simp only [AuditTree.chance, AuditTree.NonnegPay]
    intro j
    refine listToAuditTree_nonnegPay (C.t (e j).1) (e j).1.toList ∅ ?_
    intro Y hY _
    have hYsub : Y ⊆ (e j).1 := by simpa [Finset.toList_toFinset] using hY
    exact hC.2.2.2 (e j).1 (e j).2 Y (Finset.mem_powerset.mpr hYsub)
  · intro B hB
    simp only [AuditTree.chance, AuditTree.BoundedPay]
    intro j
    refine listToAuditTree_boundedPay B (C.t (e j).1) (e j).1.toList ∅ ?_
    intro Y hY _
    have hYsub : Y ⊆ (e j).1 := by simpa [Finset.toList_toFinset] using hY
    exact ⟨hC.2.2.2 (e j).1 (e j).2 Y (Finset.mem_powerset.mpr hYsub),
           hB (e j).1 (e j).2 Y (Finset.mem_powerset.mpr hYsub)⟩
  · intro S
    simp only [AuditTree.chance, AuditTree.expectedPay]
    rw [nonAdaptive_expectedPay_eq_sum_F I S hC]
    have hbr : ∀ j : Fin F.card,
        (br j).expectedPay I S =
          ∑ Y ∈ (e j).1.powerset, I.obsProb S (e j).1 Y * C.t (e j).1 Y := by
      intro j
      have h := listToAuditTree_expectedPay I S (C.t (e j).1) (e j).1.toList ∅
        (Finset.nodup_toList _) (by simp)
      simpa [br, Finset.toList_toFinset] using h
    simp_rw [w, hbr]
    calc
      ∑ j : Fin F.card, C.μ (e j).1 *
          ∑ Y ∈ (e j).1.powerset, I.obsProb S (e j).1 Y * C.t (e j).1 Y
          = ∑ A : F, C.μ A.1 *
              ∑ Y ∈ A.1.powerset, I.obsProb S A.1 Y * C.t A.1 Y :=
            Equiv.sum_comp e (fun A : F =>
              C.μ A.1 * ∑ Y ∈ A.1.powerset, I.obsProb S A.1 Y * C.t A.1 Y)
      _ = ∑ A ∈ F, C.μ A *
            ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y :=
          Finset.sum_coe_sort F (fun A =>
            C.μ A * ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y)
  · simp only [AuditTree.chance, AuditTree.expectedAuditCost]
    rw [nonAdaptive_expectedAuditCost_eq_sum_F v hC]
    have hbr : ∀ j : Fin F.card,
        (br j).expectedAuditCost I v Finset.univ = ∑ i ∈ (e j).1, v i := by
      intro j
      have h := listToAuditTree_expectedAuditCost I v Finset.univ (C.t (e j).1)
        (e j).1.toList ∅ (Finset.nodup_toList _)
      simpa [br, Finset.toList_toFinset] using h
    simp_rw [w, hbr]
    calc
      ∑ j : Fin F.card, C.μ (e j).1 * ∑ i ∈ (e j).1, v i
          = ∑ A : F, C.μ A.1 * ∑ i ∈ A.1, v i :=
            Equiv.sum_comp e (fun A : F => C.μ A.1 * ∑ i ∈ A.1, v i)
      _ = ∑ A ∈ F, C.μ A * ∑ i ∈ A, v i :=
          Finset.sum_coe_sort F (fun A => C.μ A * ∑ i ∈ A, v i)

/-! ### 3. Leaf-Weight Calculus & Universal Min-Pay Collapse (`MainTheorem1Spec (1a)`) -/

/-- `Pr_K`-weighted total leaf transfer of subtree `T` (starting from `visited`) landing on
    exact audited subset `A`. -/
def leafWeight {m : ℕ} (I : MultitaskInstance m) (A : Finset (Fin m)) :
    Finset (Fin m) → AuditTree m → ℝ
  | visited, ⟨.leaf pay, _⟩ => if visited = A then pay else 0
  | visited, ⟨.query i, ch⟩ =>
      I.p i * leafWeight I A (insert i visited) (ch true) +
        (1 - I.p i) * leafWeight I A (insert i visited) (ch false)
  | visited, ⟨.chance _ w, ch⟩ =>
      ∑ j, w j * leafWeight I A visited (ch j)

lemma expectedPay_nonneg {m : ℕ} {I : MultitaskInstance m} {F : Finset (Finset (Fin m))}
    (hI : I.Valid) (S : Finset (Fin m)) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      T.ValidAt F visited → T.NonnegPay → 0 ≤ T.expectedPay I S
  | ⟨.leaf pay, _⟩, _, _, hnn => hnn
  | ⟨.query i, ch⟩, visited, hval, hnn => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.NonnegPay] at hnn
      simp only [AuditTree.expectedPay]
      have hb := hI.succProb_bounds S i
      have h1 := expectedPay_nonneg hI S (ch true) (insert i visited) hval.2.2.1 hnn.1
      have h0 := expectedPay_nonneg hI S (ch false) (insert i visited) hval.2.2.2 hnn.2
      nlinarith
  | ⟨.chance n w, ch⟩, visited, hval, hnn => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.NonnegPay] at hnn
      simp only [AuditTree.expectedPay]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (hval.1 j) (expectedPay_nonneg hI S (ch j) visited (hval.2.2 j) (hnn j))

lemma leafWeight_nonneg {m : ℕ} {I : MultitaskInstance m} {F : Finset (Finset (Fin m))}
    (hI : I.Valid) (A : Finset (Fin m)) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      T.ValidAt F visited → T.NonnegPay → 0 ≤ leafWeight I A visited T
  | ⟨.leaf pay, _⟩, visited, _, hnn => by
      simp only [leafWeight]
      split_ifs
      · exact hnn
      · exact le_refl 0
  | ⟨.query i, ch⟩, visited, hval, hnn => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.NonnegPay] at hnn
      simp only [leafWeight]
      have hp := hI.p_pos i
      have hp1 := hI.2.2.2 i
      have h1 := leafWeight_nonneg hI A (ch true) (insert i visited) hval.2.2.1 hnn.1
      have h0 := leafWeight_nonneg hI A (ch false) (insert i visited) hval.2.2.2 hnn.2
      nlinarith
  | ⟨.chance n w, ch⟩, visited, hval, hnn => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.NonnegPay] at hnn
      simp only [leafWeight]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (hval.1 j) (leafWeight_nonneg hI A (ch j) visited (hval.2.2 j) (hnn j))

lemma leafWeight_eq_zero_of_not_subset {m : ℕ} (I : MultitaskInstance m) (A : Finset (Fin m)) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      ¬ (visited ⊆ A) → leafWeight I A visited T = 0
  | ⟨.leaf pay, _⟩, visited, hns => by
      simp only [leafWeight]
      have hne : visited ≠ A := fun h => hns (h ▸ Finset.Subset.refl _)
      simp [hne]
  | ⟨.query i, ch⟩, visited, hns => by
      have hns' : ¬ (insert i visited ⊆ A) := fun h =>
        hns (Finset.Subset.trans (Finset.subset_insert i visited) h)
      simp only [leafWeight]
      rw [leafWeight_eq_zero_of_not_subset I A (ch true) (insert i visited) hns',
          leafWeight_eq_zero_of_not_subset I A (ch false) (insert i visited) hns']
      ring
  | ⟨.chance n w, ch⟩, visited, hns => by
      simp only [leafWeight]
      exact Finset.sum_eq_zero fun j _ => by
        rw [leafWeight_eq_zero_of_not_subset I A (ch j) visited hns, mul_zero]

lemma leafWeight_eq_zero_of_not_mem {m : ℕ} (I : MultitaskInstance m)
    {F : Finset (Finset (Fin m))} (A : Finset (Fin m)) (hAF : A ∉ F) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      visited ∈ F → T.ValidAt F visited → leafWeight I A visited T = 0
  | ⟨.leaf pay, _⟩, visited, hvF, _ => by
      simp only [leafWeight]
      have hne : visited ≠ A := fun h => hAF (h ▸ hvF)
      simp [hne]
  | ⟨.query i, ch⟩, visited, _, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [leafWeight]
      rw [leafWeight_eq_zero_of_not_mem I A hAF (ch true) (insert i visited) hval.2.1 hval.2.2.1,
          leafWeight_eq_zero_of_not_mem I A hAF (ch false) (insert i visited) hval.2.1 hval.2.2.2]
      ring
  | ⟨.chance n w, ch⟩, visited, hvF, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [leafWeight]
      exact Finset.sum_eq_zero fun j _ => by
        rw [leafWeight_eq_zero_of_not_mem I A hAF (ch j) visited hvF (hval.2.2 j), mul_zero]

lemma sum_leafWeight_eq_expectedPay {m : ℕ} (I : MultitaskInstance m)
    {F : Finset (Finset (Fin m))} :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      visited ∈ F → T.ValidAt F visited →
      ∑ A ∈ F, leafWeight I A visited T = T.expectedPay I Finset.univ
  | ⟨.leaf pay, _⟩, visited, hvF, _ => by
      simp only [leafWeight, AuditTree.expectedPay]
      rw [Finset.sum_ite_eq F visited (fun _ => pay)]
      simp [hvF]
  | ⟨.query i, ch⟩, visited, _, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [leafWeight, AuditTree.expectedPay, MultitaskInstance.succProb,
        Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_leafWeight_eq_expectedPay I (ch true) (insert i visited) hval.2.1 hval.2.2.1,
          sum_leafWeight_eq_expectedPay I (ch false) (insert i visited) hval.2.1 hval.2.2.2]
  | ⟨.chance n w, ch⟩, visited, hvF, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [leafWeight, AuditTree.expectedPay]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, sum_leafWeight_eq_expectedPay I (ch j) visited hvF (hval.2.2 j)]

/-- Division-free leaf likelihood-ratio lower bound (valid including `p_i = 1`, zero `0/0`). -/
theorem expectedPay_ge_leafWeight_lr {m : ℕ} {I : MultitaskInstance m}
    {F : Finset (Finset (Fin m))} (hI : I.Valid) (S : Finset (Fin m)) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      visited ∈ F → T.ValidAt F visited → T.NonnegPay →
      ∑ A ∈ F, leafWeight I A visited T * (∏ i ∈ (A \ visited) \ S, I.rho i) ≤
        T.expectedPay I S
  | ⟨.leaf pay, _⟩, visited, hvF, _, _ => by
      simp only [leafWeight, AuditTree.expectedPay]
      have hsum : ∑ A ∈ F, (if visited = A then pay else 0) *
          (∏ i ∈ (A \ visited) \ S, I.rho i) = pay := by
        rw [Finset.sum_eq_single visited]
        · simp
        · intro A _ hne; simp [hne.symm]
        · intro h; exact absurd hvF h
      exact le_of_eq hsum
  | ⟨.query i, ch⟩, visited, _, hval, hnn => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.NonnegPay] at hnn
      have ih1 := expectedPay_ge_leafWeight_lr hI S (ch true) (insert i visited)
        hval.2.1 hval.2.2.1 hnn.1
      have ih0 := expectedPay_ge_leafWeight_lr hI S (ch false) (insert i visited)
        hval.2.1 hval.2.2.2 hnn.2
      simp only [AuditTree.expectedPay, MultitaskInstance.succProb]
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte]
        have hp : 0 ≤ I.p i := le_of_lt (hI.p_pos i)
        have h1p : 0 ≤ 1 - I.p i := sub_nonneg.mpr (hI.2.2.2 i)
        have hcomb :
            I.p i * ∑ A ∈ F, leafWeight I A (insert i visited) (ch true) *
              (∏ j ∈ (A \ insert i visited) \ S, I.rho j) +
            (1 - I.p i) * ∑ A ∈ F, leafWeight I A (insert i visited) (ch false) *
              (∏ j ∈ (A \ insert i visited) \ S, I.rho j) ≤
            I.p i * AuditTree.expectedPay I S (ch true) +
              (1 - I.p i) * AuditTree.expectedPay I S (ch false) := by
          nlinarith
        refine le_trans ?_ hcomb
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine le_of_eq (Finset.sum_congr rfl fun A _ => ?_)
        have hset : (A \ visited) \ S = (A \ insert i visited) \ S := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hxA, hxv⟩, hxS⟩
            refine ⟨⟨hxA, ?_⟩, hxS⟩
            rintro (rfl | h); exact hxS hiS; exact hxv h
          · rintro ⟨⟨hxA, hxv⟩, hxS⟩
            exact ⟨⟨hxA, fun h => hxv (Or.inr h)⟩, hxS⟩
        simp only [leafWeight, hset]
        ring
      · simp only [hiS, ↓reduceIte]
        have hq : I.q i = I.p i * I.rho i := hI.q_eq_p_mul_rho i
        have h1q : (1 - I.p i) * I.rho i ≤ 1 - I.q i := hI.one_sub_q_ge_mul_rho i
        have hE0 : 0 ≤ AuditTree.expectedPay I S (ch false) :=
          expectedPay_nonneg hI S (ch false) (insert i visited) hval.2.2.2 hnn.2
        have hstep1 :
            I.rho i * (I.p i * AuditTree.expectedPay I S (ch true) +
              (1 - I.p i) * AuditTree.expectedPay I S (ch false)) ≤
            I.q i * AuditTree.expectedPay I S (ch true) +
              (1 - I.q i) * AuditTree.expectedPay I S (ch false) := by
          rw [hq]
          nlinarith
        have hrho : 0 ≤ I.rho i := hI.rho_nonneg i
        have hp : 0 ≤ I.p i := le_of_lt (hI.p_pos i)
        have h1p : 0 ≤ 1 - I.p i := sub_nonneg.mpr (hI.2.2.2 i)
        have hstep2 :
            I.rho i * (I.p i * ∑ A ∈ F, leafWeight I A (insert i visited) (ch true) *
                (∏ j ∈ (A \ insert i visited) \ S, I.rho j) +
              (1 - I.p i) * ∑ A ∈ F, leafWeight I A (insert i visited) (ch false) *
                (∏ j ∈ (A \ insert i visited) \ S, I.rho j)) ≤
            I.rho i * (I.p i * AuditTree.expectedPay I S (ch true) +
              (1 - I.p i) * AuditTree.expectedPay I S (ch false)) := by
          refine mul_le_mul_of_nonneg_left ?_ hrho
          nlinarith
        refine le_trans ?_ (le_trans hstep2 hstep1)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun A _ => ?_)
        by_cases hsub : insert i visited ⊆ A
        · have hiA : i ∈ A := hsub (Finset.mem_insert_self i visited)
          have hins : (A \ visited) \ S = insert i ((A \ insert i visited) \ S) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨⟨hxA, hxv⟩, hxS⟩
              by_cases hxi : x = i
              · left; exact hxi
              · right; exact ⟨⟨hxA, by rintro (rfl | h); exact hxi rfl; exact hxv h⟩, hxS⟩
            · rintro (rfl | ⟨⟨hxA, hxv⟩, hxS⟩)
              · exact ⟨⟨hiA, hval.1⟩, hiS⟩
              · exact ⟨⟨hxA, fun h => hxv (Or.inr h)⟩, hxS⟩
          have hnotmem : i ∉ (A \ insert i visited) \ S := by simp
          rw [hins, Finset.prod_insert hnotmem]
          simp only [leafWeight]
          ring
        · rw [leafWeight_eq_zero_of_not_subset I A (ch true) (insert i visited) hsub,
              leafWeight_eq_zero_of_not_subset I A (ch false) (insert i visited) hsub]
          simp only [leafWeight]
          rw [leafWeight_eq_zero_of_not_subset I A (ch true) (insert i visited) hsub,
              leafWeight_eq_zero_of_not_subset I A (ch false) (insert i visited) hsub]
          ring
  | ⟨.chance n w, ch⟩, visited, hvF, hval, hnn => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.NonnegPay] at hnn
      simp only [leafWeight, AuditTree.expectedPay]
      have hcomm :
          ∑ A ∈ F, (∑ j, w j * leafWeight I A visited (ch j)) *
            (∏ i ∈ (A \ visited) \ S, I.rho i) =
          ∑ j, w j * ∑ A ∈ F, leafWeight I A visited (ch j) *
            (∏ i ∈ (A \ visited) \ S, I.rho i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => by ring
      rw [hcomm]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (expectedPay_ge_leafWeight_lr hI S (ch j) visited hvF (hval.2.2 j) (hnn j))
          (hval.1 j)

theorem adaptive_to_minPayLP {m : ℕ} {I : MultitaskInstance m}
    {F : Finset (Finset (Fin m))} (hI : I.Valid) (hF : IsDownwardClosed F)
    (T : AuditTree m) (hTv : T.Valid F) (hTnn : T.NonnegPay)
    (hTic : TreeImplementsFullEffort I T) :
    ∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w ∧
      ∑ A ∈ F, w A = T.expectedPay I Finset.univ := by
  let w : Finset (Fin m) → ℝ := fun A => leafWeight I A ∅ T
  have hsum : ∑ A ∈ F, w A = T.expectedPay I Finset.univ :=
    sum_leafWeight_eq_expectedPay I T ∅ hF.empty_mem hTv
  refine ⟨w, ⟨?_, ?_, ?_⟩, hsum⟩
  · intro A
    exact leafWeight_nonneg hI A T ∅ hTv hTnn
  · intro A hAF
    exact leafWeight_eq_zero_of_not_mem I A hAF T ∅ hF.empty_mem hTv
  · intro S
    have hlr := expectedPay_ge_leafWeight_lr hI S T ∅ hF.empty_mem hTv hTnn
    have hsimp : ∑ A ∈ F, w A * (∏ i ∈ (A \ ∅) \ S, I.rho i) =
        ∑ A ∈ F, w A * (∏ i ∈ A \ S, I.rho i) := by
      refine Finset.sum_congr rfl fun A _ => by simp
    have hdiff : ∑ A ∈ F, w A * (1 - ∏ i ∈ A \ S, I.rho i) =
        T.expectedPay I Finset.univ - ∑ A ∈ F, w A * (∏ i ∈ A \ S, I.rho i) := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hsum]
    rw [hdiff]
    have hic := hTic S
    linarith [hsimp]

theorem minPayLP_to_aon {m : ℕ} {I : MultitaskInstance m}
    {F : Finset (Finset (Fin m))} (hI : I.Valid) (hF : IsDownwardClosed F)
    (w : Finset (Fin m) → ℝ) (hw : MinPayLPFeasible I F w) :
    ∃ C : NonAdaptiveContract m, C.Valid F ∧ C.IsAoN F ∧ C.ImplementsFullEffort I ∧
      C.expectedPay I Finset.univ = ∑ A ∈ F, w A := by
  classical
  let W : ℝ := ∑ A ∈ F, w A
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun A _ => hw.1 A
  by_cases hW0 : W = 0
  · let C : NonAdaptiveContract m :=
      { μ := fun A => if A = ∅ then 1 else 0
        t := fun _ _ => 0 }
    refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro A; simp only [C]; split_ifs <;> norm_num
    · intro A hAF
      have hne : A ≠ ∅ := fun h => hAF (h ▸ hF.empty_mem)
      simp [C, hne]
    · simp only [C]
      rw [Finset.sum_ite_eq' F ∅ (fun _ => (1 : ℝ))]
      simp [hF.empty_mem]
    · intro _ _ _ _; exact le_refl 0
    · intro _ _ _ _ _; rfl
    · intro S
      have hw0 : ∀ A ∈ F, w A = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun A _ => hw.1 A)).mp hW0
      have hS := hw.2.2 S
      have hrhs : ∑ A ∈ F, w A * (1 - ∏ i ∈ A \ S, I.rho i) = 0 :=
        Finset.sum_eq_zero fun A hA => by rw [hw0 A hA, zero_mul]
      have hE : ∀ S', C.expectedPay I S' = 0 := fun S' => by
        simp [NonAdaptiveContract.expectedPay, C]
      rw [hE, hE]
      linarith
    · simp [NonAdaptiveContract.expectedPay, C, W, hW0]
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
    let C : NonAdaptiveContract m :=
      { μ := fun A => w A / W
        t := fun A Y => if Y = A then W / (∏ i ∈ A, I.p i) else 0 }
    have hprod_pos : ∀ A : Finset (Fin m), 0 < ∏ i ∈ A, I.p i :=
      fun A => Finset.prod_pos fun i _ => hI.p_pos i
    have hCval : C.Valid F := by
      refine ⟨fun A => div_nonneg (hw.1 A) (le_of_lt hW_pos), ?_, ?_, ?_⟩
      · intro A hAF; simp [C, hw.2.1 A hAF]
      · simp only [C, div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ hW0
      · intro A _ Y _
        simp only [C]
        split_ifs
        · exact div_nonneg (le_of_lt hW_pos) (le_of_lt (hprod_pos A))
        · exact le_refl 0
    have hE : ∀ S : Finset (Fin m),
        C.expectedPay I S = ∑ A ∈ F, w A * (∏ i ∈ A \ S, I.rho i) := by
      intro S
      rw [nonAdaptive_expectedPay_eq_sum_F I S hCval]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hinner : ∑ Y ∈ A.powerset, I.obsProb S A Y * C.t A Y =
          I.obsProb S A A * (W / (∏ i ∈ A, I.p i)) := by
        rw [Finset.sum_eq_single A]
        · simp [C]
        · intro Y _ hne; simp [C, hne]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl A)) h
      rw [hinner]
      have hobsA : I.obsProb S A A = (∏ i ∈ A, I.p i) * (∏ i ∈ A \ S, I.rho i) := by
        unfold MultitaskInstance.obsProb
        have h1 : ∏ i ∈ A, (if i ∈ A then I.succProb S i else 1 - I.succProb S i) =
            ∏ i ∈ A, I.succProb S i :=
          Finset.prod_congr rfl fun i hi => by simp [hi]
        rw [h1]
        have hsplit : A = (A ∩ S) ∪ (A \ S) := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (A ∩ S) (A \ S) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
        conv_lhs => rw [hsplit, Finset.prod_union hdisj]
        conv_rhs => arg 1; rw [hsplit, Finset.prod_union hdisj]
        have hL1 : ∏ i ∈ A ∩ S, I.succProb S i = ∏ i ∈ A ∩ S, I.p i :=
          Finset.prod_congr rfl fun i hi => by
            simp [MultitaskInstance.succProb, (Finset.mem_inter.mp hi).2]
        have hL2 : ∏ i ∈ A \ S, I.succProb S i =
            (∏ i ∈ A \ S, I.p i) * (∏ i ∈ A \ S, I.rho i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [MultitaskInstance.succProb, hiS, hI.q_eq_p_mul_rho i]
        rw [hL1, hL2]
        ring
      rw [hobsA]
      have hpne : (∏ i ∈ A, I.p i) ≠ 0 := ne_of_gt (hprod_pos A)
      simp only [C]
      field_simp [hW0, hpne]
    refine ⟨C, hCval, ?_, ?_, ?_⟩
    · intro A _ Y _ hne; simp [C, hne]
    · intro S
      rw [hE Finset.univ, hE S]
      have hU : ∑ A ∈ F, w A * (∏ i ∈ A \ Finset.univ, I.rho i) = ∑ A ∈ F, w A := by
        refine Finset.sum_congr rfl fun A _ => ?_
        have hs : A \ Finset.univ = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ A)
        rw [hs, Finset.prod_empty, mul_one]
      rw [hU, ← Finset.sum_sub_distrib]
      have hcongr : ∑ A ∈ F, (w A - w A * ∏ i ∈ A \ S, I.rho i) =
          ∑ A ∈ F, w A * (1 - ∏ i ∈ A \ S, I.rho i) :=
        Finset.sum_congr rfl fun A _ => by ring
      rw [hcongr]
      exact hw.2.2 S
    · rw [hE Finset.univ]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hs : A \ Finset.univ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ A)
      rw [hs, Finset.prod_empty, mul_one]

/-- Combined Main Theorem (1a): universal adaptive-to-non-adaptive `Min-Pay` collapse. -/
theorem mainTheorem1a {m : ℕ} (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (hI : I.Valid) (hF : IsDownwardClosed F) :
    (∀ T : AuditTree m, T.Valid F → T.NonnegPay → TreeImplementsFullEffort I T →
      ∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w ∧
        ∑ A ∈ F, w A = T.expectedPay I Finset.univ) ∧
    (∀ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w →
      ∃ C : NonAdaptiveContract m, C.Valid F ∧ C.IsAoN F ∧ C.ImplementsFullEffort I ∧
        C.expectedPay I Finset.univ = ∑ A ∈ F, w A) :=
  ⟨fun T hTv hTnn hTic => adaptive_to_minPayLP hI hF T hTv hTnn hTic,
   fun w hw => minPayLP_to_aon hI hF w hw⟩

/-! ### 4. Single-Shirk Telescoping, Uncertainty Principle & Tightness (`MainTheorem2Spec (2a)`) -/

lemma AuditTree.BoundedPay.nonnegPay {m : ℕ} {B : ℝ} :
    ∀ {T : AuditTree m}, T.BoundedPay B → T.NonnegPay
  | ⟨.leaf _, _⟩, h => h.1
  | ⟨.query _, _⟩, h => ⟨AuditTree.BoundedPay.nonnegPay h.1, AuditTree.BoundedPay.nonnegPay h.2⟩
  | ⟨.chance _ _, _⟩, h => fun j => AuditTree.BoundedPay.nonnegPay (h j)

lemma expectedPay_le_bound {m : ℕ} {I : MultitaskInstance m} {F : Finset (Finset (Fin m))}
    (hI : I.Valid) (S : Finset (Fin m)) (B : ℝ) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      T.ValidAt F visited → T.BoundedPay B → T.expectedPay I S ≤ B
  | ⟨.leaf _, _⟩, _, _, hb => hb.2
  | ⟨.query i, ch⟩, visited, hval, hb => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      simp only [AuditTree.expectedPay]
      have hprob := hI.succProb_bounds S i
      have h1 := expectedPay_le_bound hI S B (ch true) (insert i visited) hval.2.2.1 hb.1
      have h0 := expectedPay_le_bound hI S B (ch false) (insert i visited) hval.2.2.2 hb.2
      nlinarith
  | ⟨.chance n w, ch⟩, visited, hval, hb => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      simp only [AuditTree.expectedPay]
      calc
        ∑ j, w j * AuditTree.expectedPay I S (ch j)
            ≤ ∑ j, w j * B := Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left
                  (expectedPay_le_bound hI S B (ch j) visited (hval.2.2 j) (hb j))
                  (hval.1 j)
        _ = (∑ j, w j) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [hval.2.1, one_mul]

lemma auditProb_eq_zero_of_mem {m : ℕ} (I : MultitaskInstance m)
    {F : Finset (Finset (Fin m))} (S : Finset (Fin m)) (target : Fin m) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      target ∈ visited → T.ValidAt F visited → T.auditProb I S target = 0
  | ⟨.leaf _, _⟩, _, _, _ => rfl
  | ⟨.query i, ch⟩, visited, ht, hval => by
      simp only [AuditTree.ValidAt] at hval
      have hne : i ≠ target := fun h => hval.1 (h ▸ ht)
      simp only [AuditTree.auditProb, hne, ↓reduceIte]
      rw [auditProb_eq_zero_of_mem I S target (ch true) (insert i visited)
            (Finset.mem_insert_of_mem ht) hval.2.2.1,
          auditProb_eq_zero_of_mem I S target (ch false) (insert i visited)
            (Finset.mem_insert_of_mem ht) hval.2.2.2]
      ring
  | ⟨.chance n w, ch⟩, visited, ht, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.auditProb]
      exact Finset.sum_eq_zero fun j _ => by
        rw [auditProb_eq_zero_of_mem I S target (ch j) visited ht (hval.2.2 j), mul_zero]

lemma expectedAuditCost_eq_sum_auditProb {m : ℕ} (I : MultitaskInstance m)
    {F : Finset (Finset (Fin m))} (v : Fin m → ℝ) (S : Finset (Fin m)) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      T.ValidAt F visited →
      T.expectedAuditCost I v S = ∑ j : Fin m, v j * T.auditProb I S j
  | ⟨.leaf _, _⟩, _, _ => by
      simp [AuditTree.expectedAuditCost, AuditTree.auditProb]
  | ⟨.query i, ch⟩, visited, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.expectedAuditCost]
      rw [expectedAuditCost_eq_sum_auditProb I v S (ch true) (insert i visited) hval.2.2.1,
          expectedAuditCost_eq_sum_auditProb I v S (ch false) (insert i visited) hval.2.2.2]
      have h1 : ∑ j : Fin m, v j * AuditTree.auditProb I S j (⟨.query i, ch⟩ : AuditTree m) =
          v i + ∑ j ∈ Finset.univ.erase i,
            v j * (I.succProb S i * AuditTree.auditProb I S j (ch true) +
              (1 - I.succProb S i) * AuditTree.auditProb I S j (ch false)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp [AuditTree.auditProb]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
          simp [AuditTree.auditProb, hne]
      rw [h1]
      have ht0 : AuditTree.auditProb I S i (ch true) = 0 :=
        auditProb_eq_zero_of_mem I S i (ch true) (insert i visited)
          (Finset.mem_insert_self i visited) hval.2.2.1
      have hf0 : AuditTree.auditProb I S i (ch false) = 0 :=
        auditProb_eq_zero_of_mem I S i (ch false) (insert i visited)
          (Finset.mem_insert_self i visited) hval.2.2.2
      have hsumT : ∑ j : Fin m, v j * AuditTree.auditProb I S j (ch true) =
          ∑ j ∈ Finset.univ.erase i, v j * AuditTree.auditProb I S j (ch true) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ht0, mul_zero, zero_add]
      have hsumF : ∑ j : Fin m, v j * AuditTree.auditProb I S j (ch false) =
          ∑ j ∈ Finset.univ.erase i, v j * AuditTree.auditProb I S j (ch false) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hf0, mul_zero, zero_add]
      rw [hsumT, hsumF, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  | ⟨.chance n w, ch⟩, visited, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.expectedAuditCost, AuditTree.auditProb]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [expectedAuditCost_eq_sum_auditProb I v S (ch r) visited (hval.2.2 r), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

lemma expectedPay_eq_of_mem_visited {m : ℕ} (I : MultitaskInstance m)
    {F : Finset (Finset (Fin m))} (j : Fin m) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      j ∈ visited → T.ValidAt F visited →
      T.expectedPay I (Finset.univ.erase j) = T.expectedPay I Finset.univ
  | ⟨.leaf _, _⟩, _, _, _ => rfl
  | ⟨.query i, ch⟩, visited, hj, hval => by
      simp only [AuditTree.ValidAt] at hval
      have hij : i ≠ j := fun h => hval.1 (h ▸ hj)
      have hprob : I.succProb (Finset.univ.erase j) i = I.succProb Finset.univ i := by
        simp [MultitaskInstance.succProb, hij]
      simp only [AuditTree.expectedPay, hprob]
      rw [expectedPay_eq_of_mem_visited I j (ch true) (insert i visited)
            (Finset.mem_insert_of_mem hj) hval.2.2.1,
          expectedPay_eq_of_mem_visited I j (ch false) (insert i visited)
            (Finset.mem_insert_of_mem hj) hval.2.2.2]
  | ⟨.chance n w, ch⟩, visited, hj, hval => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.expectedPay]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [expectedPay_eq_of_mem_visited I j (ch r) visited hj (hval.2.2 r)]

/-- Single-shirk telescoping bound on any `B`-bounded adaptive tree. -/
theorem single_shirk_telescope {m : ℕ} {I : MultitaskInstance m}
    {F : Finset (Finset (Fin m))} (hI : I.Valid) (B : ℝ) (j : Fin m) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      T.ValidAt F visited → T.BoundedPay B → j ∉ visited →
      T.expectedPay I Finset.univ - T.expectedPay I (Finset.univ.erase j) ≤
        B * (I.p j - I.q j) * T.auditProb I Finset.univ j
  | ⟨.leaf _, _⟩, _, _, _, _ => by
      simp [AuditTree.expectedPay, AuditTree.auditProb]
  | ⟨.query i, ch⟩, visited, hval, hb, hjv => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      by_cases hij : i = j
      · subst hij
        have heq1 := expectedPay_eq_of_mem_visited I i (ch true) (insert i visited)
          (Finset.mem_insert_self i visited) hval.2.2.1
        have heq0 := expectedPay_eq_of_mem_visited I i (ch false) (insert i visited)
          (Finset.mem_insert_self i visited) hval.2.2.2
        have hE1_le : AuditTree.expectedPay I Finset.univ (ch true) ≤ B :=
          expectedPay_le_bound hI Finset.univ B (ch true) (insert i visited) hval.2.2.1 hb.1
        have hE0_nn : 0 ≤ AuditTree.expectedPay I Finset.univ (ch false) :=
          expectedPay_nonneg hI Finset.univ (ch false) (insert i visited) hval.2.2.2 hb.2.nonnegPay
        have hpq : 0 < I.p i - I.q i := hI.p_sub_q_pos i
        simp only [AuditTree.expectedPay, AuditTree.auditProb, ↓reduceIte,
          MultitaskInstance.succProb, Finset.mem_univ, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, heq1, heq0]
        nlinarith
      · have hj' : j ∉ insert i visited := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨Ne.symm hij, hjv⟩
        have ih1 := single_shirk_telescope hI B j (ch true) (insert i visited)
          hval.2.2.1 hb.1 hj'
        have ih0 := single_shirk_telescope hI B j (ch false) (insert i visited)
          hval.2.2.2 hb.2 hj'
        have hpi : 0 ≤ I.p i := le_of_lt (hI.p_pos i)
        have h1pi : 0 ≤ 1 - I.p i := sub_nonneg.mpr (hI.2.2.2 i)
        have hprob : I.succProb (Finset.univ.erase j) i = I.p i := by
          simp [MultitaskInstance.succProb, hij]
        simp only [AuditTree.expectedPay, AuditTree.auditProb, hij, ↓reduceIte, hprob]
        simp only [MultitaskInstance.succProb, Finset.mem_univ, ↓reduceIte]
        nlinarith
  | ⟨.chance n w, ch⟩, visited, hval, hb, hjv => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      simp only [AuditTree.expectedPay, AuditTree.auditProb]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have ihr := single_shirk_telescope hI B j (ch r) visited (hval.2.2 r) (hb r) hjv
      have hr : 0 ≤ w r := hval.1 r
      nlinarith

/-- **Theorem (2a) Part 1:** Universal Budget–Verification Uncertainty Principle. -/
theorem uncertainty_principle {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (v : Fin m → ℝ) (B : ℝ) (T : AuditTree m)
    (hI : I.Valid) (hv : ∀ i, 0 ≤ v i) (_hB : 0 ≤ B)
    (hTv : T.Valid F) (hTb : T.BoundedPay B) (hTic : TreeImplementsFullEffort I T) :
    ∑ i : Fin m, v i * I.c i / (I.p i - I.q i) ≤
      B * T.expectedAuditCost I v Finset.univ := by
  rw [expectedAuditCost_eq_sum_auditProb I v Finset.univ T ∅ hTv, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hshirk : I.shirkCost (Finset.univ.erase j) = I.c j := by
    unfold MultitaskInstance.shirkCost
    have hs : Finset.univ \ Finset.univ.erase j = {j} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
        Finset.mem_singleton, true_and, not_and]; tauto
    rw [hs, Finset.sum_singleton]
  have hic : I.c j ≤ T.expectedPay I Finset.univ - T.expectedPay I (Finset.univ.erase j) := by
    have := hTic (Finset.univ.erase j)
    rwa [hshirk] at this
  have htel := single_shirk_telescope hI B j T ∅ hTv hTb (by simp)
  have hstep : I.c j ≤ B * (I.p j - I.q j) * T.auditProb I Finset.univ j := le_trans hic htel
  have hpq : 0 < I.p j - I.q j := hI.p_sub_q_pos j
  have hmul : v j * I.c j ≤ B * (v j * T.auditProb I Finset.univ j) * (I.p j - I.q j) := by
    have := mul_le_mul_of_nonneg_left hstep (hv j)
    linarith
  exact (div_le_iff₀ hpq).mpr hmul

/-- **Theorem (2a) Part 2:** Exact tightness via 1-task randomized spot-auditing. -/
theorem spotAudit_tightness {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (v : Fin m → ℝ) (B : ℝ)
    (hI : I.Valid) (hm : 1 ≤ m) (_hF : IsDownwardClosed F) (hsing : ∀ i : Fin m, {i} ∈ F)
    (_hv : ∀ i, 0 ≤ v i) (hB : sepMinBudgetOpt I ≤ B) :
    ∃ T : AuditTree m,
      T.Valid F ∧ T.BoundedPay B ∧ TreeImplementsFullEffort I T ∧
      B * T.expectedAuditCost I v Finset.univ = ∑ i : Fin m, v i * I.c i / (I.p i - I.q i) ∧
      totalTreeCost I v T = ∑ i : Fin m, (I.p i + v i / B) * I.c i / (I.p i - I.q i) := by
  have hsep_pos : 0 < sepMinBudgetOpt I := by
    unfold sepMinBudgetOpt
    have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    refine Finset.sum_pos (fun i _ => div_pos (hI.1 i) (hI.p_sub_q_pos i)) ⟨⟨0, hm⟩, h0⟩
  have hB_pos : 0 < B := lt_of_lt_of_le hsep_pos hB
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  let α : Fin m → ℝ := fun i => I.c i / (B * (I.p i - I.q i))
  have hα_sum : ∑ i : Fin m, α i = sepMinBudgetOpt I / B := by
    unfold sepMinBudgetOpt
    simp only [α, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
    field_simp [hB_ne, hpq]
  let w : Fin (m + 1) → ℝ := Fin.lastCases (1 - sepMinBudgetOpt I / B) α
  let br : Fin (m + 1) → AuditTree m :=
    Fin.lastCases (AuditTree.leaf 0) (fun i => AuditTree.query i (AuditTree.leaf B) (AuditTree.leaf 0))
  refine ⟨AuditTree.chance (m + 1) w br, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [AuditTree.Valid, AuditTree.chance, AuditTree.ValidAt]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [w, Fin.lastCases_last]
        have : sepMinBudgetOpt I / B ≤ 1 := (div_le_one hB_pos).mpr hB
        linarith
      · intro i
        simp only [w, Fin.lastCases_castSucc, α]
        exact div_nonneg (le_of_lt (hI.1 i)) (mul_nonneg (le_of_lt hB_pos) (le_of_lt (hI.p_sub_q_pos i)))
    · rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, hα_sum]
      ring
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [br, AuditTree.leaf, AuditTree.ValidAt]
      · intro i
        simp only [br, Fin.lastCases_castSucc, AuditTree.query, AuditTree.leaf,
          AuditTree.ValidAt, Bool.cond_true, Bool.cond_false]
        exact ⟨by simp, by simpa using hsing i, trivial, trivial⟩
  · simp only [AuditTree.chance, AuditTree.BoundedPay]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [br, AuditTree.leaf, AuditTree.BoundedPay, le_of_lt hB_pos]
    · intro i
      simp [br, AuditTree.query, AuditTree.leaf, AuditTree.BoundedPay, le_of_lt hB_pos]
  · intro S
    have hE : ∀ S' : Finset (Fin m),
        (AuditTree.chance (m + 1) w br).expectedPay I S' =
          ∑ i : Fin m, I.succProb S' i * (I.c i / (I.p i - I.q i)) := by
      intro S'
      simp only [AuditTree.chance, AuditTree.expectedPay]
      rw [Fin.sum_univ_castSucc]
      simp only [w, br, Fin.lastCases_castSucc, Fin.lastCases_last, AuditTree.leaf,
        AuditTree.query, AuditTree.expectedPay, Bool.cond_true, Bool.cond_false,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [α]
      have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
      field_simp [hB_ne, hpq]
    rw [hE Finset.univ, hE S, ← Finset.sum_sub_distrib]
    have hdiff : ∑ i : Fin m,
        (I.succProb Finset.univ i * (I.c i / (I.p i - I.q i)) -
          I.succProb S i * (I.c i / (I.p i - I.q i))) = I.shirkCost S := by
      unfold MultitaskInstance.shirkCost
      have hfil : Finset.univ.filter (fun i : Fin m => i ∉ S) = Finset.univ \ S := by
        ext x; simp
      rw [← hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold MultitaskInstance.succProb
      by_cases hiS : i ∈ S
      · simp [hiS]
      · simp only [Finset.mem_univ, ↓reduceIte, hiS, not_false_eq_true]
        have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
        field_simp [hpq]
    exact le_of_eq hdiff.symm
  · simp only [AuditTree.chance, AuditTree.expectedAuditCost]
    rw [Fin.sum_univ_castSucc]
    simp only [w, br, Fin.lastCases_castSucc, Fin.lastCases_last, AuditTree.leaf,
      AuditTree.query, AuditTree.expectedAuditCost, Bool.cond_true, Bool.cond_false,
      mul_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α]
    have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
    field_simp [hB_ne, hpq]
  · unfold totalTreeCost
    simp only [AuditTree.chance, AuditTree.expectedPay, AuditTree.expectedAuditCost]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [w, br, Fin.lastCases_castSucc, Fin.lastCases_last, AuditTree.leaf,
      AuditTree.query, AuditTree.expectedPay, AuditTree.expectedAuditCost,
      Bool.cond_true, Bool.cond_false, mul_zero, add_zero,
      MultitaskInstance.succProb, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α]
    have hpq : I.p i - I.q i ≠ 0 := ne_of_gt (hI.p_sub_q_pos i)
    field_simp [hB_ne, hpq]

/-! ### 5. Finite Extremal-Tree Polytope Compactness & Stackelberg Attainment (`Thm 2a` Part 3) -/

/-- Deterministic depth-bounded decision trees with binary `{0, B}` leaf transfers. -/
inductive DetBinTree (m : ℕ) : ℕ → Type
  | leaf (payTop : Bool) : DetBinTree m 0
  | stop (d : ℕ) (payTop : Bool) : DetBinTree m (d + 1)
  | query (d : ℕ) (i : Fin m) (onSucc onFail : DetBinTree m d) : DetBinTree m (d + 1)

def detBinTreeZeroEquiv (m : ℕ) : DetBinTree m 0 ≃ Bool where
  toFun := fun | .leaf b => b
  invFun := fun b => .leaf b
  left_inv := fun | .leaf _ => rfl
  right_inv := fun _ => rfl

def detBinTreeSuccEquiv (m d : ℕ) :
    DetBinTree m (d + 1) ≃ Bool ⊕ (Fin m × DetBinTree m d × DetBinTree m d) where
  toFun
    | .stop _ b => Sum.inl b
    | .query _ i t1 t0 => Sum.inr (i, t1, t0)
  invFun
    | Sum.inl b => .stop d b
    | Sum.inr (i, t1, t0) => .query d i t1 t0
  left_inv
    | .stop _ _ => rfl
    | .query _ _ _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, _, _) => rfl

instance instFintypeDetBinTree (m : ℕ) : ∀ d : ℕ, Fintype (DetBinTree m d)
  | 0 => Fintype.ofEquiv Bool (detBinTreeZeroEquiv m).symm
  | d + 1 =>
      let _ := instFintypeDetBinTree m d
      Fintype.ofEquiv (Bool ⊕ (Fin m × DetBinTree m d × DetBinTree m d))
        (detBinTreeSuccEquiv m d).symm

/-- Embed a binary-leaf deterministic tree into `AuditTree m` at budget cap `B`. -/
def DetBinTree.toAuditTree {m : ℕ} (B : ℝ) : {d : ℕ} → DetBinTree m d → AuditTree m
  | _, .leaf b => AuditTree.leaf (if b then B else 0)
  | _, .stop _ b => AuditTree.leaf (if b then B else 0)
  | _, .query _ i t1 t0 => AuditTree.query i (t1.toAuditTree B) (t0.toAuditTree B)

lemma DetBinTree.toAuditTree_boundedPay {m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∀ {d : ℕ} (τ : DetBinTree m d), (τ.toAuditTree B).BoundedPay B
  | _, .leaf b => by
      simp only [DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.BoundedPay]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
  | _, .stop _ b => by
      simp only [DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.BoundedPay]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
  | _, .query _ _ t1 t0 => by
      simp only [DetBinTree.toAuditTree, AuditTree.query, AuditTree.BoundedPay,
        Bool.cond_true, Bool.cond_false]
      exact ⟨DetBinTree.toAuditTree_boundedPay hB t1, DetBinTree.toAuditTree_boundedPay hB t0⟩

lemma sum_detBinTree_zero {m : ℕ} (f : DetBinTree m 0 → ℝ) :
    ∑ τ : DetBinTree m 0, f τ = f (.leaf true) + f (.leaf false) := by
  rw [← Equiv.sum_comp (detBinTreeZeroEquiv m).symm f]
  simp [detBinTreeZeroEquiv, add_comm]

lemma sum_detBinTree_succ {m d : ℕ} (f : DetBinTree m (d + 1) → ℝ) :
    ∑ τ : DetBinTree m (d + 1), f τ =
      f (.stop d true) + f (.stop d false) +
        ∑ i : Fin m, ∑ τ₁ : DetBinTree m d, ∑ τ₀ : DetBinTree m d,
          f (.query d i τ₁ τ₀) := by
  rw [← Equiv.sum_comp (detBinTreeSuccEquiv m d).symm f]
  rw [Fintype.sum_sum_type]
  simp only [detBinTreeSuccEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  · simp [add_comm]
  · simp only [Fintype.sum_prod_type]

/-- Every `B`-bounded adaptive tree admits an exact convex representation over finite
    binary-leaf deterministic trees `DetBinTree m d` (`d ≥ m - |visited|`), matching
    `expectedPay` for all `S` and `expectedAuditCost` for all `v, S`. -/
theorem exists_detBinTree_mixture {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (B : ℝ) (hB : 0 < B) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)) (d : ℕ),
      m - visited.card ≤ d → T.ValidAt F visited → T.BoundedPay B →
      ∃ μ : DetBinTree m d → ℝ,
        (∀ τ, 0 ≤ μ τ) ∧
        (∀ τ, ¬ (τ.toAuditTree B).ValidAt F visited → μ τ = 0) ∧
        (∑ τ, μ τ = 1) ∧
        (∀ S, T.expectedPay I S = ∑ τ, μ τ * (τ.toAuditTree B).expectedPay I S) ∧
        (∀ v S, T.expectedAuditCost I v S =
          ∑ τ, μ τ * (τ.toAuditTree B).expectedAuditCost I v S)
  | ⟨.leaf pay, _⟩, visited, d, _, _, hb => by
      have hB_ne : B ≠ 0 := ne_of_gt hB
      have hp0 : 0 ≤ pay / B := div_nonneg hb.1 (le_of_lt hB)
      have hp1 : 0 ≤ 1 - pay / B := sub_nonneg.mpr ((div_le_one hB).mpr hb.2)
      cases d with
      | zero =>
        let μ : DetBinTree m 0 → ℝ
          | .leaf true => pay / B
          | .leaf false => 1 - pay / B
        refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
        · intro τ; cases τ with | leaf b => cases b <;> [exact hp1; exact hp0]
        · intro τ hnv
          cases τ with
          | leaf b => exact absurd (by simp [DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.ValidAt]) hnv
        · rw [sum_detBinTree_zero]; simp [μ]
        · intro S
          rw [sum_detBinTree_zero]
          simp only [μ, DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.expectedPay,
            ↓reduceIte, Bool.false_eq_true]
          field_simp [hB_ne]; ring
        · intro v S
          rw [sum_detBinTree_zero]
          simp [μ, DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.expectedAuditCost]
      | succ d' =>
        let μ : DetBinTree m (d' + 1) → ℝ
          | .stop _ true => pay / B
          | .stop _ false => 1 - pay / B
          | .query _ _ _ _ => 0
        refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
        · intro τ
          cases τ with
          | stop _ b => cases b <;> [exact hp1; exact hp0]
          | query _ _ _ _ => exact le_refl 0
        · intro τ hnv
          cases τ with
          | stop _ b =>
              exact absurd (by simp [DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.ValidAt]) hnv
          | query _ _ _ _ => rfl
        · rw [sum_detBinTree_succ]; simp [μ]
        · intro S
          rw [sum_detBinTree_succ]
          simp only [μ, DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.expectedPay,
            ↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero, add_zero]
          field_simp [hB_ne]; ring
        · intro v S
          rw [sum_detBinTree_succ]
          simp [μ, DetBinTree.toAuditTree, AuditTree.leaf, AuditTree.expectedAuditCost]
  | ⟨.query i, ch⟩, visited, d, hd, hval, hb => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      have hcard_lt : visited.card < m := by
        have hsub : insert i visited ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hval.1, Finset.card_univ, Fintype.card_fin] at hle
        omega
      cases d with
      | zero => omega
      | succ d' =>
        have hd' : m - (insert i visited).card ≤ d' := by
          rw [Finset.card_insert_of_notMem hval.1]
          omega
        rcases exists_detBinTree_mixture I F B hB (ch true) (insert i visited) d' hd'
          hval.2.2.1 hb.1 with ⟨μ₁, hμ₁_nn, hμ₁_sup, hμ₁_sum, hμ₁_pay, hμ₁_cost⟩
        rcases exists_detBinTree_mixture I F B hB (ch false) (insert i visited) d' hd'
          hval.2.2.2 hb.2 with ⟨μ₀, hμ₀_nn, hμ₀_sup, hμ₀_sum, hμ₀_pay, hμ₀_cost⟩
        let μ : DetBinTree m (d' + 1) → ℝ
          | .stop _ _ => 0
          | .query _ j τ₁ τ₀ => if j = i then μ₁ τ₁ * μ₀ τ₀ else 0
        refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
        · intro τ
          cases τ with
          | stop _ _ => exact le_refl 0
          | query _ j τ₁ τ₀ =>
              simp only [μ]
              split_ifs
              · exact mul_nonneg (hμ₁_nn τ₁) (hμ₀_nn τ₀)
              · exact le_refl 0
        · intro τ hnv
          cases τ with
          | stop _ _ => rfl
          | query _ j τ₁ τ₀ =>
              simp only [μ]
              split_ifs with hji
              · subst hji
                simp only [DetBinTree.toAuditTree, AuditTree.query, AuditTree.ValidAt,
                  Bool.cond_true, Bool.cond_false] at hnv
                by_cases h1 : (τ₁.toAuditTree B).ValidAt F (insert j visited)
                · have h0 : ¬ (τ₀.toAuditTree B).ValidAt F (insert j visited) := fun h0 =>
                    hnv ⟨hval.1, hval.2.1, h1, h0⟩
                  rw [hμ₀_sup τ₀ h0, mul_zero]
                · rw [hμ₁_sup τ₁ h1, zero_mul]
              · rfl
        · rw [sum_detBinTree_succ]
          simp only [μ, zero_add]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            simp_rw [← Finset.mul_sum, hμ₀_sum, mul_one]
            exact hμ₁_sum
          · intro j _ hne
            simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro S
          rw [sum_detBinTree_succ]
          simp only [μ, zero_mul, zero_add]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, DetBinTree.toAuditTree, AuditTree.query, AuditTree.expectedPay,
              Bool.cond_true, Bool.cond_false]
            have hinner : ∀ τ₁ : DetBinTree m d',
                ∑ τ₀ : DetBinTree m d', μ₁ τ₁ * μ₀ τ₀ *
                  (I.succProb S i * (τ₁.toAuditTree B).expectedPay I S +
                    (1 - I.succProb S i) * (τ₀.toAuditTree B).expectedPay I S) =
                μ₁ τ₁ * (I.succProb S i * (τ₁.toAuditTree B).expectedPay I S +
                  (1 - I.succProb S i) * AuditTree.expectedPay I S (ch false)) := by
              intro τ₁
              have hrew : ∀ τ₀ : DetBinTree m d',
                  μ₁ τ₁ * μ₀ τ₀ *
                    (I.succProb S i * (τ₁.toAuditTree B).expectedPay I S +
                      (1 - I.succProb S i) * (τ₀.toAuditTree B).expectedPay I S) =
                  μ₁ τ₁ * (I.succProb S i * (τ₁.toAuditTree B).expectedPay I S) * μ₀ τ₀ +
                  μ₁ τ₁ * (1 - I.succProb S i) *
                    (μ₀ τ₀ * (τ₀.toAuditTree B).expectedPay I S) := fun τ₀ => by ring
              simp_rw [hrew]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  hμ₀_sum, ← hμ₀_pay S]
              ring
            simp_rw [hinner]
            have hrew2 : ∀ τ₁ : DetBinTree m d',
                μ₁ τ₁ * (I.succProb S i * (τ₁.toAuditTree B).expectedPay I S +
                  (1 - I.succProb S i) * AuditTree.expectedPay I S (ch false)) =
                I.succProb S i * (μ₁ τ₁ * (τ₁.toAuditTree B).expectedPay I S) +
                ((1 - I.succProb S i) * AuditTree.expectedPay I S (ch false)) * μ₁ τ₁ :=
              fun τ₁ => by ring
            simp_rw [hrew2]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                hμ₁_sum, ← hμ₁_pay S]
            ring
          · intro j _ hne; simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro v S
          rw [sum_detBinTree_succ]
          simp only [μ, zero_mul, zero_add]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, DetBinTree.toAuditTree, AuditTree.query,
              AuditTree.expectedAuditCost, Bool.cond_true, Bool.cond_false]
            have hinner : ∀ τ₁ : DetBinTree m d',
                ∑ τ₀ : DetBinTree m d', μ₁ τ₁ * μ₀ τ₀ *
                  (v i + I.succProb S i * (τ₁.toAuditTree B).expectedAuditCost I v S +
                    (1 - I.succProb S i) * (τ₀.toAuditTree B).expectedAuditCost I v S) =
                μ₁ τ₁ * (v i + I.succProb S i * (τ₁.toAuditTree B).expectedAuditCost I v S +
                  (1 - I.succProb S i) * AuditTree.expectedAuditCost I v S (ch false)) := by
              intro τ₁
              have hrew : ∀ τ₀ : DetBinTree m d',
                  μ₁ τ₁ * μ₀ τ₀ *
                    (v i + I.succProb S i * (τ₁.toAuditTree B).expectedAuditCost I v S +
                      (1 - I.succProb S i) * (τ₀.toAuditTree B).expectedAuditCost I v S) =
                  μ₁ τ₁ * (v i + I.succProb S i * (τ₁.toAuditTree B).expectedAuditCost I v S) *
                    μ₀ τ₀ +
                  μ₁ τ₁ * (1 - I.succProb S i) *
                    (μ₀ τ₀ * (τ₀.toAuditTree B).expectedAuditCost I v S) := fun τ₀ => by ring
              simp_rw [hrew]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  hμ₀_sum, ← hμ₀_cost v S]
              ring
            simp_rw [hinner]
            have hrew2 : ∀ τ₁ : DetBinTree m d',
                μ₁ τ₁ * (v i + I.succProb S i * (τ₁.toAuditTree B).expectedAuditCost I v S +
                  (1 - I.succProb S i) * AuditTree.expectedAuditCost I v S (ch false)) =
                (v i + (1 - I.succProb S i) * AuditTree.expectedAuditCost I v S (ch false)) *
                  μ₁ τ₁ +
                I.succProb S i * (μ₁ τ₁ * (τ₁.toAuditTree B).expectedAuditCost I v S) :=
              fun τ₁ => by ring
            simp_rw [hrew2]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                hμ₁_sum, ← hμ₁_cost v S]
            ring
          · intro j _ hne; simp [hne]
          · intro hi; exact absurd (Finset.mem_univ i) hi
  | ⟨.chance n w, ch⟩, visited, d, hd, hval, hb => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      have hex : ∀ j : Fin n, ∃ μj : DetBinTree m d → ℝ,
          (∀ τ, 0 ≤ μj τ) ∧
          (∀ τ, ¬ (τ.toAuditTree B).ValidAt F visited → μj τ = 0) ∧
          (∑ τ, μj τ = 1) ∧
          (∀ S, AuditTree.expectedPay I S (ch j) =
            ∑ τ, μj τ * (τ.toAuditTree B).expectedPay I S) ∧
          (∀ v S, AuditTree.expectedAuditCost I v S (ch j) =
            ∑ τ, μj τ * (τ.toAuditTree B).expectedAuditCost I v S) :=
        fun j => exists_detBinTree_mixture I F B hB (ch j) visited d hd (hval.2.2 j) (hb j)
      choose μj hμj_nn hμj_sup hμj_sum hμj_pay hμj_cost using hex
      let μ : DetBinTree m d → ℝ := fun τ => ∑ j : Fin n, w j * μj j τ
      refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
      · intro τ
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hval.1 j) (hμj_nn j τ)
      · intro τ hnv
        exact Finset.sum_eq_zero fun j _ => by rw [hμj_sup j τ hnv, mul_zero]
      · simp only [μ]
        rw [Finset.sum_comm]
        calc
          ∑ j : Fin n, ∑ τ : DetBinTree m d, w j * μj j τ
              = ∑ j : Fin n, w j * ∑ τ : DetBinTree m d, μj j τ :=
                Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ j : Fin n, w j := Finset.sum_congr rfl fun j _ => by rw [hμj_sum j, mul_one]
          _ = 1 := hval.2.1
      · intro S
        simp only [AuditTree.expectedPay, μ]
        simp_rw [hμj_pay _ S, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => by ring
      · intro v S
        simp only [AuditTree.expectedAuditCost, μ]
        simp_rw [hμj_cost _ v S, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => by ring

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hadd : Continuous (fun a => f i a + ∑ j ∈ s, f j a) := h1.add h2
      simpa [Finset.sum_insert hi] using hadd

/-- **Theorem (2a) Part 3:** Compactness of the finite extremal-tree polytope and global
    Stackelberg equilibrium attainment over ALL randomized adaptive trees `AuditTree m`. -/
theorem finite_budget_equilibrium_attainment {m : ℕ} (I : MultitaskInstance m)
    (F : Finset (Finset (Fin m))) (v : Fin m → ℝ) (B : ℝ)
    (_hI : I.Valid) (_hF : IsDownwardClosed F) (hB : 0 < B) (_hv : ∀ i, 0 ≤ v i)
    (hfeas : ∃ T : AuditTree m, T.Valid F ∧ T.BoundedPay B ∧ TreeImplementsFullEffort I T) :
    ∃ Tstar : AuditTree m,
      Tstar.Valid F ∧ Tstar.BoundedPay B ∧ TreeImplementsFullEffort I Tstar ∧
      ∀ T : AuditTree m, T.Valid F → T.BoundedPay B → TreeImplementsFullEffort I T →
        totalTreeCost I v Tstar ≤ totalTreeCost I v T := by
  classical
  let P : Set (DetBinTree m m → ℝ) :=
    { μ | (∀ τ, 0 ≤ μ τ) ∧
          (∀ τ, ¬ (τ.toAuditTree B).Valid F → μ τ = 0) ∧
          (∑ τ, μ τ = 1) ∧
          ∀ S : Finset (Fin m),
            I.shirkCost S ≤ ∑ τ, μ τ *
              ((τ.toAuditTree B).expectedPay I Finset.univ -
                (τ.toAuditTree B).expectedPay I S) }
  have hP_sub : P ⊆ Set.pi Set.univ (fun _ : DetBinTree m m => Set.Icc (0 : ℝ) 1) := by
    intro μ hμ τ _
    refine ⟨hμ.1 τ, ?_⟩
    rw [← hμ.2.2.1]
    exact Finset.single_le_sum (fun σ _ => hμ.1 σ) (Finset.mem_univ τ)
  have hP_closed : IsClosed P := by
    have h1 : IsClosed { μ : DetBinTree m m → ℝ | ∀ τ, 0 ≤ μ τ } := by
      have : { μ : DetBinTree m m → ℝ | ∀ τ, 0 ≤ μ τ } =
          ⋂ τ, { μ | (0 : ℝ) ≤ μ τ } := by ext μ; simp
      rw [this]
      exact isClosed_iInter fun τ => isClosed_le continuous_const (continuous_apply τ)
    have h2 : IsClosed { μ : DetBinTree m m → ℝ | ∀ τ, ¬ (τ.toAuditTree B).Valid F → μ τ = 0 } := by
      have : { μ : DetBinTree m m → ℝ | ∀ τ, ¬ (τ.toAuditTree B).Valid F → μ τ = 0 } =
          ⋂ τ, ⋂ (_ : ¬ (τ.toAuditTree B).Valid F), { μ | μ τ = 0 } := by ext μ; simp
      rw [this]
      exact isClosed_iInter fun τ => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply τ) continuous_const
    have h3 : IsClosed { μ : DetBinTree m m → ℝ | ∑ τ, μ τ = 1 } :=
      isClosed_eq (continuous_finset_sum_real _ _ fun τ _ => continuous_apply τ) continuous_const
    have h4 : IsClosed { μ : DetBinTree m m → ℝ |
        ∀ S : Finset (Fin m), I.shirkCost S ≤ ∑ τ, μ τ *
          ((τ.toAuditTree B).expectedPay I Finset.univ - (τ.toAuditTree B).expectedPay I S) } := by
      have : { μ : DetBinTree m m → ℝ |
          ∀ S : Finset (Fin m), I.shirkCost S ≤ ∑ τ, μ τ *
            ((τ.toAuditTree B).expectedPay I Finset.univ - (τ.toAuditTree B).expectedPay I S) } =
          ⋂ S : Finset (Fin m), { μ | I.shirkCost S ≤ ∑ τ, μ τ *
            ((τ.toAuditTree B).expectedPay I Finset.univ - (τ.toAuditTree B).expectedPay I S) } := by
        ext μ; simp
      rw [this]
      exact isClosed_iInter fun S =>
        isClosed_le continuous_const
          (continuous_finset_sum_real _ _ fun τ _ => (continuous_apply τ).mul continuous_const)
    have hP_eq : P = { μ | ∀ τ, 0 ≤ μ τ } ∩
        ({ μ | ∀ τ, ¬ (τ.toAuditTree B).Valid F → μ τ = 0 } ∩
         ({ μ | ∑ τ, μ τ = 1 } ∩
          { μ | ∀ S : Finset (Fin m), I.shirkCost S ≤ ∑ τ, μ τ *
            ((τ.toAuditTree B).expectedPay I Finset.univ - (τ.toAuditTree B).expectedPay I S) })) := by
      ext μ; simp [P]
    rw [hP_eq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hP_compact : IsCompact P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  have hP_nonempty : P.Nonempty := by
    rcases hfeas with ⟨T₀, hT₀v, hT₀b, hT₀ic⟩
    rcases exists_detBinTree_mixture I F B hB T₀ ∅ m (by simp) hT₀v hT₀b with
      ⟨μ₀, hnn, hsup, hsum, hpay, _⟩
    refine ⟨μ₀, hnn, hsup, hsum, fun S => ?_⟩
    have hic := hT₀ic S
    rw [hpay Finset.univ, hpay S, ← Finset.sum_sub_distrib] at hic
    have hcongr : ∑ τ, (μ₀ τ * (τ.toAuditTree B).expectedPay I Finset.univ -
        μ₀ τ * (τ.toAuditTree B).expectedPay I S) =
        ∑ τ, μ₀ τ * ((τ.toAuditTree B).expectedPay I Finset.univ -
          (τ.toAuditTree B).expectedPay I S) :=
      Finset.sum_congr rfl fun τ _ => by ring
    rwa [hcongr] at hic
  let obj : (DetBinTree m m → ℝ) → ℝ :=
    fun μ => ∑ τ, μ τ * totalTreeCost I v (τ.toAuditTree B)
  have hobj_cont : Continuous obj :=
    continuous_finset_sum_real _ _ fun τ _ => (continuous_apply τ).mul continuous_const
  rcases hP_compact.exists_isMinOn hP_nonempty hobj_cont.continuousOn with
    ⟨μstar, hμstar_mem, hμstar_min⟩
  let e : Fin (Fintype.card (DetBinTree m m)) ≃ DetBinTree m m :=
    (Fintype.equivFin (DetBinTree m m)).symm
  let w : Fin (Fintype.card (DetBinTree m m)) → ℝ := fun j => μstar (e j)
  let br : Fin (Fintype.card (DetBinTree m m)) → AuditTree m := fun j =>
    if ((e j).toAuditTree B).Valid F then (e j).toAuditTree B else AuditTree.leaf 0
  let Tstar : AuditTree m := AuditTree.chance (Fintype.card (DetBinTree m m)) w br
  have hTstar_pay : ∀ S, Tstar.expectedPay I S =
      ∑ τ, μstar τ * (τ.toAuditTree B).expectedPay I S := by
    intro S
    simp only [Tstar, AuditTree.chance, AuditTree.expectedPay]
    have hterm : ∀ j, w j * (br j).expectedPay I S =
        μstar (e j) * ((e j).toAuditTree B).expectedPay I S := by
      intro j
      simp only [w, br]
      split_ifs with hvj
      · rfl
      · rw [hμstar_mem.2.1 (e j) hvj, zero_mul, zero_mul]
    simp_rw [hterm]
    exact Equiv.sum_comp e (fun τ => μstar τ * (τ.toAuditTree B).expectedPay I S)
  have hTstar_cost : Tstar.expectedAuditCost I v Finset.univ =
      ∑ τ, μstar τ * (τ.toAuditTree B).expectedAuditCost I v Finset.univ := by
    simp only [Tstar, AuditTree.chance, AuditTree.expectedAuditCost]
    have hterm : ∀ j, w j * (br j).expectedAuditCost I v Finset.univ =
        μstar (e j) * ((e j).toAuditTree B).expectedAuditCost I v Finset.univ := by
      intro j
      simp only [w, br]
      split_ifs with hvj
      · rfl
      · rw [hμstar_mem.2.1 (e j) hvj, zero_mul, zero_mul]
    simp_rw [hterm]
    exact Equiv.sum_comp e (fun τ => μstar τ * (τ.toAuditTree B).expectedAuditCost I v Finset.univ)
  refine ⟨Tstar, ?_, ?_, ?_, ?_⟩
  · simp only [Tstar, AuditTree.Valid, AuditTree.chance, AuditTree.ValidAt]
    refine ⟨fun j => hμstar_mem.1 (e j), ?_, ?_⟩
    · calc
        ∑ j, μstar (e j) = ∑ τ, μstar τ := Equiv.sum_comp e μstar
        _ = 1 := hμstar_mem.2.2.1
    · intro j
      simp only [br]
      split_ifs with hvj
      · exact hvj
      · simp [AuditTree.leaf, AuditTree.ValidAt]
  · simp only [Tstar, AuditTree.chance, AuditTree.BoundedPay]
    intro j
    simp only [br]
    split_ifs
    · exact DetBinTree.toAuditTree_boundedPay (le_of_lt hB) (e j)
    · simp [AuditTree.leaf, AuditTree.BoundedPay, le_of_lt hB]
  · intro S
    rw [hTstar_pay Finset.univ, hTstar_pay S, ← Finset.sum_sub_distrib]
    have hcongr : ∑ τ, (μstar τ * (τ.toAuditTree B).expectedPay I Finset.univ -
        μstar τ * (τ.toAuditTree B).expectedPay I S) =
        ∑ τ, μstar τ * ((τ.toAuditTree B).expectedPay I Finset.univ -
          (τ.toAuditTree B).expectedPay I S) :=
      Finset.sum_congr rfl fun τ _ => by ring
    rw [hcongr]
    exact hμstar_mem.2.2.2 S
  · intro T hTv hTb hTic
    rcases exists_detBinTree_mixture I F B hB T ∅ m (by simp) hTv hTb with
      ⟨μ, hnn, hsup, hsum, hpay, hcost⟩
    have hμ_mem : μ ∈ P := by
      refine ⟨hnn, hsup, hsum, fun S => ?_⟩
      have hic := hTic S
      rw [hpay Finset.univ, hpay S, ← Finset.sum_sub_distrib] at hic
      have hcongr : ∑ τ, (μ τ * (τ.toAuditTree B).expectedPay I Finset.univ -
          μ τ * (τ.toAuditTree B).expectedPay I S) =
          ∑ τ, μ τ * ((τ.toAuditTree B).expectedPay I Finset.univ -
            (τ.toAuditTree B).expectedPay I S) :=
        Finset.sum_congr rfl fun τ _ => by ring
      rwa [hcongr] at hic
    have hmin := hμstar_min hμ_mem
    have hTstar_tot : totalTreeCost I v Tstar = obj μstar := by
      unfold totalTreeCost
      rw [hTstar_pay Finset.univ, hTstar_cost, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => by unfold totalTreeCost; ring
    have hT_tot : totalTreeCost I v T = obj μ := by
      unfold totalTreeCost
      rw [hpay Finset.univ, hcost v Finset.univ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => by unfold totalTreeCost; ring
    rw [hTstar_tot, hT_tot]
    exact hmin

end AuditedMultitask

end
