module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 8: Submodularity, Exact `k = 2` Min-Cut, Non-Prefix Failure & `Partition` NP-Hardness (Thm 4)

Proves `MainTheorem4Spec`:
- `(4a-i)` IC-slack submodularity `icSlack(T₁ ∪ T₂) + icSlack(T₁ ∩ T₂) ≤ icSlack(T₁) + icSlack(T₂)`
  for every downward-closed family `F` and nonnegative LP weights `w`.
- `(4a-ii)` Exact `k = 2` `s`-`t` Min-Cut identity
  `stCutCap I w T = icSlack I (uniformAuditFamily m 2) w T + ∑ i, max (-d_i) 0`
  with nonnegative symmetric edge capacities `minCutEdgeWeight I w i j ≥ 0`.
- `(4a-iii)` Exact `k = 1` closed form `sepMinPayOpt I` for `LP_MinPay(F_1)`.
- `(4a-iv)` Explicit `m = 5, k = 2` non-prefix binding witness (`154/15 < 34/3`) with strictly
  increasing stand-alone payments, prefix+suffix primal, 3-term Farkas dual, and 4-pair full primal.
- `(4b)` Exact `HasPartition a H ↔ ∃ T, Valid ∧ NonnegPay ∧ ImplementsFullEffort ∧ E_K[t] ≤ 16 H^2 / (8 H^2 - 1)`
  NP-hardness equivalence for all `H ≥ 2`, `a i ≥ 1`, `∑ a i = 2 H`.
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. IC-Slack Submodularity (`MainTheorem4Spec (4a-i)`) -/

/-- Product of `[0, 1]`-valued `ρ_i` lies in `[0, 1]`. -/
lemma prod_rho_bounds {m : ℕ} {I : MultitaskInstance m} (hI : I.Valid) (S : Finset (Fin m)) :
    0 ≤ (∏ i ∈ S, I.rho i) ∧ (∏ i ∈ S, I.rho i) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h0 := hI.rho_nonneg a
      have h1 := le_of_lt (hI.rho_lt_one a)
      refine ⟨mul_nonneg h0 ih.1, ?_⟩
      calc
        I.rho a * (∏ i ∈ s, I.rho i) ≤ 1 * 1 := mul_le_mul h1 ih.2 ih.1 (by norm_num)
        _ = 1 := one_mul 1

/-- Pointwise supermodularity of `T ↦ ∏_{i ∈ A ∩ T} ρ_i` for every `A ⊆ K`. -/
lemma prod_rho_inter_supermodular {m : ℕ} {I : MultitaskInstance m} (hI : I.Valid)
    (A T₁ T₂ : Finset (Fin m)) :
    (∏ i ∈ A ∩ T₁, I.rho i) + (∏ i ∈ A ∩ T₂, I.rho i) ≤
      (∏ i ∈ A ∩ (T₁ ∪ T₂), I.rho i) + (∏ i ∈ A ∩ (T₁ ∩ T₂), I.rho i) := by
  set C := A ∩ (T₁ ∩ T₂)
  set D₁ := (A ∩ T₁) \ T₂
  set D₂ := (A ∩ T₂) \ T₁
  have hCD1 : Disjoint C D₁ :=
    Finset.disjoint_left.mpr fun i hC hD => (Finset.mem_sdiff.mp hD).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hC).2).2
  have hCD2 : Disjoint C D₂ :=
    Finset.disjoint_left.mpr fun i hC hD => (Finset.mem_sdiff.mp hD).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hC).2).1
  have hD12 : Disjoint D₁ D₂ :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
  have hAT1 : A ∩ T₁ = C ∪ D₁ := by
    ext i; simp only [C, D₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hAT2 : A ∩ T₂ = C ∪ D₂ := by
    ext i; simp only [C, D₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hAU : A ∩ (T₁ ∪ T₂) = (C ∪ D₁) ∪ D₂ := by
    ext i; simp only [C, D₁, D₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hCD1_D2 : Disjoint (C ∪ D₁) D₂ := Finset.disjoint_union_left.mpr ⟨hCD2, hD12⟩
  rw [hAT1, hAT2, hAU, Finset.prod_union hCD1, Finset.prod_union hCD2,
      Finset.prod_union hCD1_D2, Finset.prod_union hCD1]
  have hrC := (prod_rho_bounds hI C).1
  have hr1 := (prod_rho_bounds hI D₁).2
  have hr2 := (prod_rho_bounds hI D₂).2
  have hfact :
      (∏ i ∈ C, I.rho i) * (∏ i ∈ D₁, I.rho i) * (∏ i ∈ D₂, I.rho i) + (∏ i ∈ C, I.rho i) -
      ((∏ i ∈ C, I.rho i) * (∏ i ∈ D₁, I.rho i) + (∏ i ∈ C, I.rho i) * (∏ i ∈ D₂, I.rho i)) =
      (∏ i ∈ C, I.rho i) * ((1 - ∏ i ∈ D₁, I.rho i) * (1 - ∏ i ∈ D₂, I.rho i)) := by ring
  have hnn : 0 ≤ (∏ i ∈ C, I.rho i) * ((1 - ∏ i ∈ D₁, I.rho i) * (1 - ∏ i ∈ D₂, I.rho i)) :=
    mul_nonneg hrC (mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hr2))
  linarith

/-- **Main Theorem 4 (4a-i):** IC-slack `icSlack I F w` is submodular on `2^K`. -/
theorem icSlack_submodular {m : ℕ} (I : MultitaskInstance m) (F : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℝ) (hI : I.Valid) (hw : ∀ A, 0 ≤ w A) (T₁ T₂ : Finset (Fin m)) :
    icSlack I F w (T₁ ∪ T₂) + icSlack I F w (T₁ ∩ T₂) ≤
      icSlack I F w T₁ + icSlack I F w T₂ := by
  unfold icSlack
  have hc_mod : (∑ i ∈ T₁ ∪ T₂, I.c i) + (∑ i ∈ T₁ ∩ T₂, I.c i) =
      (∑ i ∈ T₁, I.c i) + (∑ i ∈ T₂, I.c i) := Finset.sum_union_inter
  have hsub :
      (∑ A ∈ F, w A * (1 - ∏ i ∈ A ∩ (T₁ ∪ T₂), I.rho i)) +
        (∑ A ∈ F, w A * (1 - ∏ i ∈ A ∩ (T₁ ∩ T₂), I.rho i)) ≤
      (∑ A ∈ F, w A * (1 - ∏ i ∈ A ∩ T₁, I.rho i)) +
        (∑ A ∈ F, w A * (1 - ∏ i ∈ A ∩ T₂, I.rho i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    have hsup := prod_rho_inter_supermodular hI A T₁ T₂
    have hmul := mul_le_mul_of_nonneg_left hsup (hw A)
    linarith
  linarith

/-! ### 2. Exact `k = 2` `s`-`t` Min-Cut Identity (`MainTheorem4Spec (4a-ii)`) -/

/-- Pairwise cut capacities `e_{ij} = (1/2) w({i, j}) (1 - ρ_i)(1 - ρ_j)` are nonnegative. -/
theorem minCutEdgeWeight_nonneg {m : ℕ} (I : MultitaskInstance m) (w : Finset (Fin m) → ℝ)
    (hI : I.Valid) (hw : ∀ A, 0 ≤ w A) (i j : Fin m) :
    0 ≤ minCutEdgeWeight I w i j := by
  unfold minCutEdgeWeight
  split_ifs
  · exact le_refl 0
  · have h1 : 0 ≤ 1 - I.rho i := sub_nonneg.mpr (le_of_lt (hI.rho_lt_one i))
    have h2 : 0 ≤ 1 - I.rho j := sub_nonneg.mpr (le_of_lt (hI.rho_lt_one j))
    have h3 : 0 ≤ w {i, j} := hw {i, j}
    positivity

/-- Double-counting unordered pairs `{i, j}` via ordered distinct pairs `(i, j)`. -/
lemma two_mul_sum_powersetCard_two {m : ℕ} (g : Finset (Fin m) → ℝ) :
    2 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, g A =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g {i, j} := by
  have hpair : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (if ({i, j} : Finset (Fin m)) = A then g A else 0) =
        2 * g A := by
    intro A hA
    have hAc : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAc
    have hinner : ∀ i : Fin m,
        ∑ j ∈ Finset.univ.erase i, (if ({i, j} : Finset (Fin m)) = {a, b} then g {a, b} else 0) =
          (if i = a then g {a, b} else 0) + (if i = b then g {a, b} else 0) := by
      intro i
      by_cases hia : i = a
      · subst i
        have hba : b ≠ a := Ne.symm hab
        have hmem : b ∈ (Finset.univ : Finset (Fin m)).erase a :=
          Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase a,
            (if ({a, j} : Finset (Fin m)) = {a, b} then g {a, b} else 0) =
              if j = b then g {a, b} else 0 := by
          intro j hj
          have hja : j ≠ a := (Finset.mem_erase.mp hj).1
          by_cases hjb : j = b
          · subst j; simp
          · have hne : ({a, j} : Finset (Fin m)) ≠ {a, b} := by
              intro heq
              have : j ∈ ({a, b} : Finset (Fin m)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> contradiction
            simp [hne, hjb]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [hmem, hab]
      · by_cases hib : i = b
        · subst i
          have hmem : a ∈ (Finset.univ : Finset (Fin m)).erase b :=
            Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
          have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase b,
              (if ({b, j} : Finset (Fin m)) = {a, b} then g {a, b} else 0) =
                if j = a then g {a, b} else 0 := by
            intro j hj
            have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
            by_cases hja : j = a
            · subst j
              have hcomm : ({b, a} : Finset (Fin m)) = {a, b} := Finset.pair_comm b a
              simp [hcomm]
            · have hne : ({b, j} : Finset (Fin m)) ≠ {a, b} := by
                intro heq
                have : j ∈ ({a, b} : Finset (Fin m)) := by rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
              simp [hne, hja]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hmem, hia]
        · have hzero : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              (if ({i, j} : Finset (Fin m)) = {a, b} then g {a, b} else 0) = 0 := by
            intro j _
            have hne : ({i, j} : Finset (Fin m)) ≠ {a, b} := by
              intro heq
              have : i ∈ ({a, b} : Finset (Fin m)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> contradiction
            simp [hne]
          rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
          simp [hia, hib]
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_add_distrib]
    simp [Finset.mem_univ, two_mul]
  calc
    2 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, g A
        = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, 2 * g A := by rw [Finset.mul_sum]
    _ = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            (if ({i, j} : Finset (Fin m)) = A then g A else 0) :=
          (Finset.sum_congr rfl hpair).symm
    _ = ∑ i : Fin m, ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          ∑ j ∈ Finset.univ.erase i,
            (if ({i, j} : Finset (Fin m)) = A then g A else 0) := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            (if ({i, j} : Finset (Fin m)) = A then g A else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g {i, j} := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hmem : ({i, j} : Finset (Fin m)) ∈ (Finset.univ : Finset (Fin m)).powersetCard 2 :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Ne.symm hji)⟩
          rw [Finset.sum_ite_eq (Finset.univ.powersetCard 2) {i, j}]
          simp [hmem]

/-- Decomposing `uniformAuditFamily m 2` into `∅`, singletons `{i}`, and pairs `{i, j}`. -/
lemma sum_uniformAuditFamily_two {m : ℕ} (f : Finset (Fin m) → ℝ) :
    ∑ A ∈ uniformAuditFamily m 2, f A =
      f ∅ + (∑ i : Fin m, f {i}) +
        ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, f A := by
  have hfib :
      ∑ A ∈ uniformAuditFamily m 2, f A =
      ∑ r ∈ Finset.range 3, ∑ A ∈ (uniformAuditFamily m 2).filter (fun A => A.card = r), f A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 3)]
    intro A hA
    have hle : A.card ≤ 2 := (Finset.mem_filter.mp hA).2
    exact Finset.mem_range.mpr (by omega)
  rw [hfib, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (uniformAuditFamily m 2).filter (fun A => A.card = 0) = {∅} := by
    ext A; simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_eq_zero, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; simp
  have h1 : (uniformAuditFamily m 2).filter (fun A => A.card = 1) =
      (Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))) := by
    ext A
    simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_image, Finset.card_eq_one]
    constructor
    · rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨by simp, a, rfl⟩
  have h2 : (uniformAuditFamily m 2).filter (fun A => A.card = 2) =
      (Finset.univ : Finset (Fin m)).powersetCard 2 := by
    ext A; simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]; omega
  rw [h0, h1, h2, Finset.sum_singleton, Finset.sum_image]
  intro a _ b _ h; exact Finset.singleton_injective h

/-- **Main Theorem 4 (4a-ii):** Exact `k = 2` `s`-`t` Min-Cut identity. -/
theorem stCutCap_eq_icSlack {m : ℕ} (I : MultitaskInstance m) (w : Finset (Fin m) → ℝ)
    (T : Finset (Fin m)) :
    stCutCap I w T =
      icSlack I (uniformAuditFamily m 2) w T +
        ∑ i : Fin m, max (-minCutVertexWeight I w i) 0 := by
  have hmax_id : ∀ x : ℝ, max x 0 - max (-x) 0 = x := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have hvert :
      (∑ i ∈ Finset.univ \ T, max (-minCutVertexWeight I w i) 0) +
        (∑ i ∈ T, max (minCutVertexWeight I w i) 0) =
      (∑ i : Fin m, max (-minCutVertexWeight I w i) 0) + ∑ i ∈ T, minCutVertexWeight I w i := by
    have huniv :
        ∑ i : Fin m, max (-minCutVertexWeight I w i) 0 =
        (∑ i ∈ T, max (-minCutVertexWeight I w i) 0) +
          (∑ i ∈ Finset.univ \ T, max (-minCutVertexWeight I w i) 0) := by
      have hdisj : Disjoint T (Finset.univ \ T) := Finset.disjoint_sdiff
      have hun : T ∪ (Finset.univ \ T) = Finset.univ := by ext x; simp
      conv_lhs => rw [← hun]
      rw [Finset.sum_union hdisj]
    have hdiff :
        (∑ i ∈ T, max (minCutVertexWeight I w i) 0) -
          (∑ i ∈ T, max (-minCutVertexWeight I w i) 0) =
        ∑ i ∈ T, minCutVertexWeight I w i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hmax_id (minCutVertexWeight I w i)
    linarith
  unfold stCutCap
  rw [hvert]
  suffices hmain :
      (∑ i ∈ T, minCutVertexWeight I w i) +
        (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, minCutEdgeWeight I w i j) =
      icSlack I (uniformAuditFamily m 2) w T by linarith
  -- Expand icSlack over uniformAuditFamily m 2
  unfold icSlack
  rw [sum_uniformAuditFamily_two]
  have hempty : w ∅ * (1 - ∏ i ∈ ∅ ∩ T, I.rho i) = 0 := by simp
  have hsing :
      ∑ i : Fin m, w {i} * (1 - ∏ x ∈ ({i} : Finset (Fin m)) ∩ T, I.rho x) =
      ∑ i ∈ T, w {i} * (1 - I.rho i) := by
    have hterm : ∀ i : Fin m,
        w {i} * (1 - ∏ x ∈ ({i} : Finset (Fin m)) ∩ T, I.rho x) =
        if i ∈ T then w {i} * (1 - I.rho i) else 0 := by
      intro i
      by_cases hi : i ∈ T
      · have hinter : ({i} : Finset (Fin m)) ∩ T = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, hi⟩
        simp [hi]
      · have hinter : ({i} : Finset (Fin m)) ∩ T = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hx⟩; exact hi hx
        rw [hinter]; simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => i ∈ T) = T := by ext i; simp
    rw [hfilt]
  -- Pair terms: multiply both sides by 2 to match ordered-pair double sum
  have hpairs :
      2 * (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            w A * (1 - ∏ x ∈ A ∩ T, I.rho x)) =
      2 * ((∑ i ∈ T, ∑ j ∈ Finset.univ.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) +
           (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, minCutEdgeWeight I w i j)) := by
    rw [two_mul_sum_powersetCard_two]
    have hpair_val : ∀ (i j : Fin m), j ≠ i →
        w {i, j} * (1 - ∏ x ∈ ({i, j} : Finset (Fin m)) ∩ T, I.rho x) =
        if i ∈ T then
          if j ∈ T then w {i, j} * (1 - I.rho i * I.rho j)
          else w {i, j} * (1 - I.rho i)
        else
          if j ∈ T then w {i, j} * (1 - I.rho j)
          else 0 := by
      intro i j hji
      have hij : i ≠ j := Ne.symm hji
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · have hinter : ({i, j} : Finset (Fin m)) ∩ T = {i, j} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl) <;> simp [hi, hj]
        rw [hinter, Finset.prod_pair hij]; simp [hi, hj]
      · have hinter : ({i, j} : Finset (Fin m)) ∩ T = {i} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · exact absurd hx hj
          · rintro rfl; exact ⟨Or.inl rfl, hi⟩
        rw [hinter]; simp [hi, hj]
      · have hinter : ({i, j} : Finset (Fin m)) ∩ T = {j} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exact absurd hx hi
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hj⟩
        rw [hinter]; simp [hi, hj]
      · have hinter : ({i, j} : Finset (Fin m)) ∩ T = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hx⟩
          · exact hi hx
          · exact hj hx
        rw [hinter]; simp [hi, hj]
    -- Split LHS over i ∈ T vs i ∈ univ \ T, and j ∈ T.erase i vs j ∈ univ \ T
    have hdisjT : Disjoint T (Finset.univ \ T) := Finset.disjoint_sdiff
    have hunionT : T ∪ (Finset.univ \ T) = Finset.univ := by ext x; simp
    have herase_in : ∀ i ∈ T, (Finset.univ.erase i) = T.erase i ∪ (Finset.univ \ T) := by
      intro i hi; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_sdiff]; constructor
      · intro hji; by_cases hj : j ∈ T
        · exact Or.inl ⟨hji, hj⟩
        · exact Or.inr ⟨trivial, hj⟩
      · rintro (⟨hji, _⟩ | ⟨_, hj⟩)
        · exact hji
        · intro h; subst h; exact hj hi
    have herase_in_disj : ∀ i ∈ T, Disjoint (T.erase i) (Finset.univ \ T) := fun i _ =>
      Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
    have herase_out : ∀ i ∈ Finset.univ \ T,
        (Finset.univ.erase i) = T ∪ ((Finset.univ \ T).erase i) := by
      intro i hi; have hni := (Finset.mem_sdiff.mp hi).2
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_sdiff]; constructor
      · intro hji; by_cases hj : j ∈ T
        · exact Or.inl hj
        · exact Or.inr ⟨hji, trivial, hj⟩
      · rintro (hj | ⟨hji, _, _⟩)
        · intro h; subst h; exact hni hj
        · exact hji
    have herase_out_disj : ∀ i ∈ Finset.univ \ T, Disjoint T ((Finset.univ \ T).erase i) := fun i _ =>
      Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h2).2).2 h1
    have hLHS :
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, w {i, j} * (1 - ∏ x ∈ ({i, j} : Finset (Fin m)) ∩ T, I.rho x) =
        (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i * I.rho j)) +
        2 * (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, w {i, j} * (1 - I.rho i)) := by
      conv_lhs =>
        arg 1
        rw [← hunionT]
      rw [Finset.sum_union hdisjT]
      have hA :
          ∑ i ∈ T, ∑ j ∈ Finset.univ.erase i,
            w {i, j} * (1 - ∏ x ∈ ({i, j} : Finset (Fin m)) ∩ T, I.rho x) =
          (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i * I.rho j)) +
          (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, w {i, j} * (1 - I.rho i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [herase_in i hi, Finset.sum_union (herase_in_disj i hi)]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [hpair_val i j (Finset.mem_erase.mp hj).1]
          simp [hi, (Finset.mem_erase.mp hj).2]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hnj := (Finset.mem_sdiff.mp hj).2
          have hji : j ≠ i := fun h => hnj (h ▸ hi)
          rw [hpair_val i j hji]
          simp [hi, hnj]
      have hB :
          ∑ i ∈ Finset.univ \ T, ∑ j ∈ Finset.univ.erase i,
            w {i, j} * (1 - ∏ x ∈ ({i, j} : Finset (Fin m)) ∩ T, I.rho x) =
          ∑ i ∈ T, ∑ j ∈ Finset.univ \ T, w {i, j} * (1 - I.rho i) := by
        have h1 :
            ∑ i ∈ Finset.univ \ T, ∑ j ∈ Finset.univ.erase i,
              w {i, j} * (1 - ∏ x ∈ ({i, j} : Finset (Fin m)) ∩ T, I.rho x) =
            ∑ i ∈ Finset.univ \ T, ∑ j ∈ T, w {i, j} * (1 - I.rho j) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hni := (Finset.mem_sdiff.mp hi).2
          rw [herase_out i hi, Finset.sum_union (herase_out_disj i hi)]
          have hzero :
              ∑ j ∈ (Finset.univ \ T).erase i,
                w {i, j} * (1 - ∏ x ∈ ({i, j} : Finset (Fin m)) ∩ T, I.rho x) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji := (Finset.mem_erase.mp hj).1
            have hnj := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
            rw [hpair_val i j hji]; simp [hni, hnj]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun h => hni (h ▸ hj)
          rw [hpair_val i j hji]; simp [hni, hj]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.pair_comm]
      rw [hA, hB]; ring
    -- Split RHS over j ∈ T.erase i vs j ∈ univ \ T
    have hRHS_in :
        2 * (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) =
        ∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i * I.rho j) := by
      have hswap :
          ∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2 =
          ∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho j) * (1 + I.rho i) / 2 := by
        have hrew : ∀ f : Fin m → Fin m → ℝ,
            ∑ i ∈ T, ∑ j ∈ T.erase i, f i j = ∑ i ∈ T, ∑ j ∈ T, if j ≠ i then f i j else 0 := by
          intro f
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          have hfeq : T.filter (fun j => j ≠ i) = T.erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase]; exact and_comm
          rw [hfeq]
        rw [hrew, hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, Finset.pair_comm]
      calc
        2 * (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2)
            = (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) +
              (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho j) * (1 + I.rho i) / 2) := by
                rw [← hswap]; ring
        _ = ∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i * I.rho j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
    have hRHS_split :
        ∑ i ∈ T, ∑ j ∈ Finset.univ.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2 =
        (∑ i ∈ T, ∑ j ∈ T.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) +
        (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [herase_in i hi, Finset.sum_union (herase_in_disj i hi)]
    have hRHS_cross :
        (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) +
        (∑ i ∈ T, ∑ j ∈ Finset.univ \ T, minCutEdgeWeight I w i j) =
        ∑ i ∈ T, ∑ j ∈ Finset.univ \ T, w {i, j} * (1 - I.rho i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
      unfold minCutEdgeWeight
      simp only [hij, ↓reduceIte]
      ring
    rw [hLHS, hRHS_split]
    linarith
  have hdv :
      ∑ i ∈ T, minCutVertexWeight I w i =
      (∑ i ∈ T, w {i} * (1 - I.rho i)) +
      (∑ i ∈ T, ∑ j ∈ Finset.univ.erase i, w {i, j} * (1 - I.rho i) * (1 + I.rho j) / 2) -
      ∑ i ∈ T, I.c i := by
    unfold minCutVertexWeight
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-! ### 3. Exact `k = 1` Closed Form (`MainTheorem4Spec (4a-iii)`) -/

/-- Decomposing `uniformAuditFamily m 1` into `∅` and singletons `{i}`. -/
lemma sum_uniformAuditFamily_one {m : ℕ} (f : Finset (Fin m) → ℝ) :
    ∑ A ∈ uniformAuditFamily m 1, f A = f ∅ + ∑ i : Fin m, f {i} := by
  have hfib :
      ∑ A ∈ uniformAuditFamily m 1, f A =
      ∑ r ∈ Finset.range 2, ∑ A ∈ (uniformAuditFamily m 1).filter (fun A => A.card = r), f A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 2)]
    intro A hA
    have hle : A.card ≤ 1 := (Finset.mem_filter.mp hA).2
    exact Finset.mem_range.mpr (by omega)
  rw [hfib, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (uniformAuditFamily m 1).filter (fun A => A.card = 0) = {∅} := by
    ext A; simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_eq_zero, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; simp
  have h1 : (uniformAuditFamily m 1).filter (fun A => A.card = 1) =
      (Finset.univ : Finset (Fin m)).image (fun i => ({i} : Finset (Fin m))) := by
    ext A
    simp only [uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_image, Finset.card_eq_one]
    constructor
    · rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨by simp, a, rfl⟩
  rw [h0, h1, Finset.sum_singleton, Finset.sum_image]
  intro a _ b _ h; exact Finset.singleton_injective h

/-- **Main Theorem 4 (4a-iii):** Exact `k = 1` `Min-Pay` LP closed form `sepMinPayOpt I`. -/
theorem minPayLP_k1_closed_form {m : ℕ} (I : MultitaskInstance m) (hI : I.Valid) :
    (∀ w : Finset (Fin m) → ℝ, MinPayLPFeasible I (uniformAuditFamily m 1) w →
      sepMinPayOpt I ≤ ∑ A ∈ uniformAuditFamily m 1, w A) ∧
    (∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I (uniformAuditFamily m 1) w ∧
      ∑ A ∈ uniformAuditFamily m 1, w A = sepMinPayOpt I) := by
  constructor
  · intro w hw
    have hcoord : ∀ i : Fin m, I.c i / (1 - I.rho i) ≤ w {i} := by
      intro i
      have hic := hw.2.2 (Finset.univ.erase i)
      have hsh : I.shirkCost (Finset.univ.erase i) = I.c i := by
        unfold MultitaskInstance.shirkCost
        have hsd : (Finset.univ : Finset (Fin m)) \ Finset.univ.erase i = {i} := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            Finset.mem_singleton, true_and, not_and]; tauto
        rw [hsd, Finset.sum_singleton]
      rw [hsh, sum_uniformAuditFamily_one] at hic
      have hterm : ∀ j : Fin m,
          w {j} * (1 - ∏ x ∈ ({j} : Finset (Fin m)) \ Finset.univ.erase i, I.rho x) =
          if j = i then w {i} * (1 - I.rho i) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hsd : ({j} : Finset (Fin m)) \ Finset.univ.erase j = {j} := by
            ext x; simp
          rw [hsd]; simp
        · have hsd : ({j} : Finset (Fin m)) \ Finset.univ.erase i = ∅ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase,
              Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
            rintro ⟨rfl, hx⟩; exact hji hx
          rw [hsd]; simp [hji]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq'] at hic
      simp only [Finset.empty_sdiff, Finset.prod_empty, sub_self, mul_zero, zero_add,
                 Finset.mem_univ, ↓reduceIte] at hic
      have hpos : 0 < 1 - I.rho i := sub_pos.mpr (hI.rho_lt_one i)
      exact (div_le_iff₀ hpos).mpr (by linarith)
    unfold sepMinPayOpt
    rw [sum_uniformAuditFamily_one]
    have hsum : ∑ i : Fin m, I.c i / (1 - I.rho i) ≤ ∑ i : Fin m, w {i} :=
      Finset.sum_le_sum fun i _ => hcoord i
    linarith [hw.1 ∅]
  · let w : Finset (Fin m) → ℝ := fun A =>
      if A.card = 1 then ∑ i ∈ A, I.c i / (1 - I.rho i) else 0
    refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro A
      simp only [w]
      split_ifs
      · exact Finset.sum_nonneg fun i _ => div_nonneg (le_of_lt (hI.1 i)) (sub_nonneg.mpr (le_of_lt (hI.rho_lt_one i)))
      · exact le_refl 0
    · intro A hA
      have hne : A.card ≠ 1 := fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, by omega⟩)
      simp [w, hne]
    · intro S
      rw [sum_uniformAuditFamily_one]
      have hw0 : w ∅ = 0 := by simp [w]
      rw [hw0, zero_mul, zero_add]
      have hterm : ∀ i : Fin m,
          w {i} * (1 - ∏ x ∈ ({i} : Finset (Fin m)) \ S, I.rho x) =
          if i ∈ Finset.univ \ S then I.c i else 0 := by
        intro i
        have hwi : w {i} = I.c i / (1 - I.rho i) := by simp [w]
        rw [hwi]
        by_cases hi : i ∈ S
        · have hsd : ({i} : Finset (Fin m)) \ S = ∅ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h⟩; exact h hi
          rw [hsd]; simp [hi]
        · have hsd : ({i} : Finset (Fin m)) \ S = {i} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro rfl; exact ⟨rfl, hi⟩
          rw [hsd, Finset.prod_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hi, not_false_eq_true, ↓reduceIte]
          have hne : 1 - I.rho i ≠ 0 := ne_of_gt (sub_pos.mpr (hI.rho_lt_one i))
          field_simp [hne]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => i ∈ Finset.univ \ S) = Finset.univ \ S := by
        ext i; simp
      rw [hfilt]; exact le_refl _
    · rw [sum_uniformAuditFamily_one]
      have hw0 : w ∅ = 0 := by simp [w]
      rw [hw0, zero_add]
      unfold sepMinPayOpt
      refine Finset.sum_congr rfl fun i _ => by simp [w]

/-! ### 4. Explicit `m = 5, k = 2` Non-Prefix Binding Witness (`MainTheorem4Spec (4a-iv)`) -/

/-- Canonical `m = 5, k = 2` instance witnessing prefix+suffix failure (`154/15 < 34/3`). -/
noncomputable def nonPrefixInstance5 : MultitaskInstance 5 where
  c := fun i => match i.val with
    | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 4
  p := fun _ => 1
  q := fun i => match i.val with
    | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 / 4 | 3 => 3 / 4 | _ => 1 / 2

lemma nonPrefixInstance5_valid :
    nonPrefixInstance5.Valid ∧ IsNonPrefixInstance nonPrefixInstance5 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [nonPrefixInstance5]
  · intro i; fin_cases i <;> norm_num [nonPrefixInstance5]
  · intro i; fin_cases i <;> norm_num [nonPrefixInstance5]
  · intro i; simp [nonPrefixInstance5]
  · simp [IsNonPrefixInstance, nonPrefixInstance5]

/-- Product of `f` over `{a, b} \ S` for distinct `a ≠ b`. -/
lemma prod_pair_sdiff {m : ℕ} (a b : Fin m) (hab : a ≠ b) (S : Finset (Fin m)) (f : Fin m → ℝ) :
    ∏ i ∈ ({a, b} : Finset (Fin m)) \ S, f i =
      (if a ∈ S then 1 else f a) * (if b ∈ S then 1 else f b) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have h : ({a, b} : Finset (Fin m)) \ S = ∅ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]; rintro ⟨rfl | rfl, hnot⟩ <;> contradiction
    rw [h]; simp [ha, hb]
  · have h : ({a, b} : Finset (Fin m)) \ S = {b} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact absurd ha hnot
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hb⟩
    rw [h]; simp [ha, hb]
  · have h : ({a, b} : Finset (Fin m)) \ S = {a} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · rfl
        · exact absurd hb hnot
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
    rw [h]; simp [ha, hb]
  · have h : ({a, b} : Finset (Fin m)) \ S = {a, b} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr rfl, hb⟩
    rw [h, Finset.prod_pair hab]; simp [ha, hb]

/-- Product of `f` over `{a, b} ∩ (univ \ S)` equals `prod_pair_sdiff`. -/
lemma inter_compl_eq_sdiff {m : ℕ} (A S : Finset (Fin m)) :
    A ∩ (Finset.univ \ S) = A \ S := by
  ext x; simp [Finset.mem_inter, Finset.mem_sdiff]

/-- **Main Theorem 4 (4a-iv):** Explicit `m = 5, k = 2` prefix+suffix failure (`154/15 < 34/3`). -/
theorem nonPrefix_witness_4a :
    (∃ I : MultitaskInstance 5, I.Valid ∧ IsNonPrefixInstance I) ∧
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
        ∑ A ∈ uniformAuditFamily 5 2, w A = 34 / 3) := by
  refine ⟨⟨nonPrefixInstance5, nonPrefixInstance5_valid⟩, ?_⟩
  intro I hI hNP
  rcases hNP with ⟨hc0, hc1, hc2, hc3, hc4, hp, hq0, hq1, hq2, hq3, hq4⟩
  have hr0 : I.rho 0 = 1 / 4 := by simp [MultitaskInstance.rho, hp, hq0]
  have hr1 : I.rho 1 = 1 / 2 := by simp [MultitaskInstance.rho, hp, hq1]
  have hr2 : I.rho 2 = 1 / 4 := by simp [MultitaskInstance.rho, hp, hq2]
  have hr3 : I.rho 3 = 3 / 4 := by simp [MultitaskInstance.rho, hp, hq3]
  have hr4 : I.rho 4 = 1 / 2 := by simp [MultitaskInstance.rho, hp, hq4]
  have hshirk : ∀ S : Finset (Fin 5),
      I.shirkCost S =
        (if (0 : Fin 5) ∈ S then 0 else 1) +
        (if (1 : Fin 5) ∈ S then 0 else 1) +
        (if (2 : Fin 5) ∈ S then 0 else 2) +
        (if (3 : Fin 5) ∈ S then 0 else 1) +
        (if (4 : Fin 5) ∈ S then 0 else 4) := by
    intro S
    unfold MultitaskInstance.shirkCost
    have hfilt : (Finset.univ : Finset (Fin 5)) \ S =
        (Finset.univ : Finset (Fin 5)).filter (fun i => i ∉ S) := by ext i; simp
    rw [hfilt, Finset.sum_filter, Fin.sum_univ_five]
    simp only [hc0, hc1, hc2, hc3, hc4]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Strictly increasing stand-alone payments u = (4/3, 2, 8/3, 4, 8)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.lt_def] at hij <;>
      try omega
    all_goals norm_num [hc0, hc1, hc2, hc3, hc4, hr0, hr1, hr2, hr3, hr4]
  · -- (2) Prefix+suffix primal w_pref with total payment 154/15
    set p02 : Finset (Fin 5) := {0, 2}
    set p04 : Finset (Fin 5) := {0, 4}
    set p24 : Finset (Fin 5) := {2, 4}
    let w : Finset (Fin 5) → ℝ := fun A =>
      if A = p02 then 4 / 15 else if A = p04 then 38 / 15 else if A = p24 then 112 / 15 else 0
    have hsub3 : ({p02, p04, p24} : Finset (Finset (Fin 5))) ⊆ uniformAuditFamily 5 2 := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    have hsum3 : ∀ g : Finset (Fin 5) → ℝ,
        ∑ A ∈ uniformAuditFamily 5 2, w A * g A =
          (4 / 15) * g p02 + (38 / 15) * g p04 + (112 / 15) * g p24 := by
      intro g
      rw [← Finset.sum_subset hsub3]
      · have h12 : p02 ≠ p04 := by decide
        have h13 : p02 ≠ p24 := by decide
        have h23 : p04 ≠ p24 := by decide
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
        simp only [w, h12.symm, h13.symm, h23.symm, ↓reduceIte]
        ring
      · intro A _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [w, hnot.1, hnot.2.1, hnot.2.2]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro A; simp only [w]; split_ifs <;> norm_num
    · intro A hA
      have hnot : A ∉ ({p02, p04, p24} : Finset (Finset (Fin 5))) := fun h => hA (hsub3 h)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [w, hnot.1, hnot.2.1, hnot.2.2]
    · have h1 := hsum3 (fun _ => 1)
      simp only [mul_one] at h1
      rw [h1]; norm_num
    · intro S hPS
      unfold icSlack
      rw [hsum3]
      change 0 ≤ _ - I.shirkCost S
      rw [hshirk S, inter_compl_eq_sdiff, inter_compl_eq_sdiff, inter_compl_eq_sdiff,
          prod_pair_sdiff 0 2 (by decide), prod_pair_sdiff 0 4 (by decide),
          prod_pair_sdiff 2 4 (by decide), hr0, hr2, hr4]
      rcases hPS with ⟨r, hr5, rfl⟩ | ⟨r, hr5, rfl⟩
      · have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> norm_num
      · have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> norm_num
  · -- (3) Exact 3-term Farkas dual lower bound 34/3 over all adaptive trees
    intro T hTvalid hTnn hTIC
    obtain ⟨w, hwFeas, hwSum⟩ :=
      adaptive_to_minPayLP hI (uniformAuditFamily_downwardClosed 5 2) T hTvalid hTnn hTIC
    rw [← hwSum]
    set S₁ : Finset (Fin 5) := ∅
    set S₂ : Finset (Fin 5) := {0, 2}
    set S₃ : Finset (Fin 5) := {0, 1, 2, 4}
    have hic1 := hwFeas.2.2 S₁
    have hic2 := hwFeas.2.2 S₂
    have hic3 := hwFeas.2.2 S₃
    have hsh1 : I.shirkCost S₁ = 9 := by rw [hshirk S₁]; simp [S₁]; norm_num
    have hsh2 : I.shirkCost S₂ = 6 := by
      rw [hshirk S₂]; simp [S₂]; norm_num
    have hsh3 : I.shirkCost S₃ = 1 := by
      rw [hshirk S₃]; simp [S₃]
    have hdual_coeff : ∀ A ∈ uniformAuditFamily 5 2,
        (8 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₁, I.rho i) +
        (4 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₂, I.rho i) +
        (2 / 3 : ℝ) * (1 - ∏ i ∈ A \ S₃, I.rho i) ≤ 1 := by
      intro A hA
      have hAc : A.card ≤ 2 := (Finset.mem_filter.mp hA).2
      have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have hsing_sdiff : ∀ S : Finset (Fin 5),
            ∏ i ∈ ({a} : Finset (Fin 5)) \ S, I.rho i = if a ∈ S then 1 else I.rho a := by
          intro S
          by_cases ha : a ∈ S
          · have hsd : ({a} : Finset (Fin 5)) \ S = ∅ := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty,
                iff_false]; rintro ⟨rfl, h⟩; exact h ha
            rw [hsd]; simp [ha]
          · have hsd : ({a} : Finset (Fin 5)) \ S = {a} := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · exact fun h => h.1
              · rintro rfl; exact ⟨rfl, ha⟩
            rw [hsd]; simp [ha]
        rw [hsing_sdiff S₁, hsing_sdiff S₂, hsing_sdiff S₃]
        fin_cases a <;> simp [S₁, S₂, S₃, hr0, hr1, hr2, hr3, hr4] <;> norm_num
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        rw [prod_pair_sdiff a b hab S₁, prod_pair_sdiff a b hab S₂, prod_pair_sdiff a b hab S₃]
        fin_cases a <;> fin_cases b <;>
          try exact absurd rfl hab
        all_goals (simp [S₁, S₂, S₃, hr0, hr1, hr2, hr3, hr4]; norm_num)
    have hcomb :
        (34 / 3 : ℝ) ≤
          ∑ A ∈ uniformAuditFamily 5 2, w A *
            ((8 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₁, I.rho i) +
             (4 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₂, I.rho i) +
             (2 / 3 : ℝ) * (1 - ∏ i ∈ A \ S₃, I.rho i)) := by
      have hlin :
          (8 / 9 : ℝ) * I.shirkCost S₁ + (4 / 9 : ℝ) * I.shirkCost S₂ + (2 / 3 : ℝ) * I.shirkCost S₃ ≤
          (8 / 9 : ℝ) * (∑ A ∈ uniformAuditFamily 5 2, w A * (1 - ∏ i ∈ A \ S₁, I.rho i)) +
          (4 / 9 : ℝ) * (∑ A ∈ uniformAuditFamily 5 2, w A * (1 - ∏ i ∈ A \ S₂, I.rho i)) +
          (2 / 3 : ℝ) * (∑ A ∈ uniformAuditFamily 5 2, w A * (1 - ∏ i ∈ A \ S₃, I.rho i)) := by
        linarith
      rw [hsh1, hsh2, hsh3] at hlin
      have hrew :
          (8 / 9 : ℝ) * (∑ A ∈ uniformAuditFamily 5 2, w A * (1 - ∏ i ∈ A \ S₁, I.rho i)) +
          (4 / 9 : ℝ) * (∑ A ∈ uniformAuditFamily 5 2, w A * (1 - ∏ i ∈ A \ S₂, I.rho i)) +
          (2 / 3 : ℝ) * (∑ A ∈ uniformAuditFamily 5 2, w A * (1 - ∏ i ∈ A \ S₃, I.rho i)) =
          ∑ A ∈ uniformAuditFamily 5 2, w A *
            ((8 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₁, I.rho i) +
             (4 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₂, I.rho i) +
             (2 / 3 : ℝ) * (1 - ∏ i ∈ A \ S₃, I.rho i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => by ring
      linarith
    have hupper :
        ∑ A ∈ uniformAuditFamily 5 2, w A *
          ((8 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₁, I.rho i) +
           (4 / 9 : ℝ) * (1 - ∏ i ∈ A \ S₂, I.rho i) +
           (2 / 3 : ℝ) * (1 - ∏ i ∈ A \ S₃, I.rho i)) ≤
        ∑ A ∈ uniformAuditFamily 5 2, w A := by
      refine Finset.sum_le_sum fun A hA => ?_
      simpa [mul_one] using mul_le_mul_of_nonneg_left (hdual_coeff A hA) (hwFeas.1 A)
    linarith
  · -- (4) Full primal w_full achieving exact optimum 34/3 across all 32 subsets S
    set q04 : Finset (Fin 5) := {0, 4}
    set q13 : Finset (Fin 5) := {1, 3}
    set q23 : Finset (Fin 5) := {2, 3}
    set q24 : Finset (Fin 5) := {2, 4}
    set q34 : Finset (Fin 5) := {3, 4}
    let wf : Finset (Fin 5) → ℝ := fun A =>
      if A = q04 then 8 / 3
      else if A = q13 then 8 / 3
      else if A = q23 then 4 / 9
      else if A = q24 then 14 / 3
      else if A = q34 then 8 / 9
      else 0
    have hsub5 : ({q04, q13, q23, q24, q34} : Finset (Finset (Fin 5))) ⊆ uniformAuditFamily 5 2 := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    have hsum5 : ∀ g : Finset (Fin 5) → ℝ,
        ∑ A ∈ uniformAuditFamily 5 2, wf A * g A =
          (8 / 3) * g q04 + (8 / 3) * g q13 + (4 / 9) * g q23 + (14 / 3) * g q24 + (8 / 9) * g q34 := by
      intro g
      rw [← Finset.sum_subset hsub5]
      · have hne1 : q04 ∉ ({q13, q23, q24, q34} : Finset (Finset (Fin 5))) := by decide
        have hne2 : q13 ∉ ({q23, q24, q34} : Finset (Finset (Fin 5))) := by decide
        have hne3 : q23 ∉ ({q24, q34} : Finset (Finset (Fin 5))) := by decide
        have hne4 : q24 ∉ ({q34} : Finset (Finset (Fin 5))) := by decide
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
            Finset.sum_insert hne4, Finset.sum_singleton]
        have hd12 : q13 ≠ q04 := by decide
        have hd13 : q23 ≠ q04 := by decide
        have hd23 : q23 ≠ q13 := by decide
        have hd14 : q24 ≠ q04 := by decide
        have hd24 : q24 ≠ q13 := by decide
        have hd34 : q24 ≠ q23 := by decide
        have hd15 : q34 ≠ q04 := by decide
        have hd25 : q34 ≠ q13 := by decide
        have hd35 : q34 ≠ q23 := by decide
        have hd45 : q34 ≠ q24 := by decide
        simp only [wf, hd12, hd13, hd23, hd14, hd24, hd34, hd15, hd25, hd35, hd45, ↓reduceIte]
        ring
      · intro A _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [wf, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2]
    refine ⟨wf, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro A; simp only [wf]; split_ifs <;> norm_num
    · intro A hA
      have hnot : A ∉ ({q04, q13, q23, q24, q34} : Finset (Finset (Fin 5))) := fun h => hA (hsub5 h)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [wf, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2]
    · intro S
      rw [hshirk S, hsum5,
          prod_pair_sdiff 0 4 (by decide), prod_pair_sdiff 1 3 (by decide),
          prod_pair_sdiff 2 3 (by decide), prod_pair_sdiff 2 4 (by decide),
          prod_pair_sdiff 3 4 (by decide), hr0, hr1, hr2, hr3, hr4]
      by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h1 : (1 : Fin 5) ∈ S <;>
        by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
        by_cases h4 : (4 : Fin 5) ∈ S <;>
        simp only [h0, h1, h2, h3, h4, ↓reduceIte] <;> norm_num
    · have h1 := hsum5 (fun _ => 1)
      simp only [mul_one] at h1
      rw [h1]; norm_num

/-! ### 5. Exact `Partition ↔ Min-Pay` NP-Hardness Reduction (`MainTheorem4Spec (4b)`) -/

/-- Weierstrass product lower bound: `1 - ∑ x_i ≤ ∏ (1 - x_i)` for `x_i ∈ [0, 1]`. -/
lemma weierstrass_prod_lower {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
      have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a t)
      have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
      have ht1 : ∀ i ∈ t, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
      have hih := ih ht0 ht1
      have hsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
      have h1a : 0 ≤ 1 - x a := sub_nonneg.mpr ha1
      have hmul := mul_le_mul_of_nonneg_left hih h1a
      nlinarith

/-- Bonferroni second-order product upper bound: `∏ (1 - x_i) ≤ 1 - ∑ x_i + (1/2) (∑ x_i)^2`
    for all `x_i ∈ [0, 1]`. -/
lemma bonferroni_prod_upper {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    ∏ i ∈ s, (1 - x i) ≤ 1 - (∑ i ∈ s, x i) + (1 / 2 : ℝ) * (∑ i ∈ s, x i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
      have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a t)
      have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
      have ht1 : ∀ i ∈ t, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
      have hih := ih ht0 ht1
      have h1a : 0 ≤ 1 - x a := sub_nonneg.mpr ha1
      have hmul := mul_le_mul_of_nonneg_left hih h1a
      have hsq : 0 ≤ x a ^ 2 := sq_nonneg (x a)
      have hsq2 : 0 ≤ x a * (∑ i ∈ t, x i) ^ 2 := mul_nonneg ha0 (sq_nonneg _)
      nlinarith

/-- Canonical `Partition → Min-Pay` reduction instance (`ε = 1 / (4 H^3)`). -/
noncomputable def partitionInstance {n : ℕ} (a : Fin n → ℕ) (H : ℕ) : MultitaskInstance n where
  c := fun i => (1 / (4 * (H : ℝ) ^ 3)) * (a i : ℝ)
  p := fun _ => 1
  q := fun i => 1 - (1 / (4 * (H : ℝ) ^ 3)) * (a i : ℝ)

lemma partitionInstance_valid {n : ℕ} (a : Fin n → ℕ) (H : ℕ)
    (hH : 2 ≤ H) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin n, a i = 2 * H) :
    (partitionInstance a H).Valid ∧ IsPartitionInstance a H (partitionInstance a H) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have heps_pos : 0 < (1 : ℝ) / (4 * (H : ℝ) ^ 3) := by positivity
  have hai_le : ∀ i : Fin n, a i ≤ 2 * H := fun i => by
    have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · intro i
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (by have := ha i; omega)
    exact mul_pos heps_pos hai_pos
  · intro i
    have haiR : (a i : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hai_le i
    have hprod_le : (1 / (4 * (H : ℝ) ^ 3)) * (a i : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((H : ℝ) - 2)]
    simp only [partitionInstance]; linarith
  · intro i
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (by have := ha i; omega)
    have hprod_pos : 0 < (1 / (4 * (H : ℝ) ^ 3)) * (a i : ℝ) := mul_pos heps_pos hai_pos
    simp only [partitionInstance]; linarith
  · intro i; simp [partitionInstance]

/-- **Main Theorem 4 (4b):** Exact `HasPartition a H ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)`
    NP-hardness equivalence under heterogeneous integer verification costs. -/
theorem partition_iff_minPay_4b {n : ℕ} (a : Fin n → ℕ) (H : ℕ)
    (hH : 2 ≤ H) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin n, a i = 2 * H) :
    (∃ I : MultitaskInstance n, I.Valid ∧ IsPartitionInstance a H I) ∧
    ∀ I : MultitaskInstance n, I.Valid → IsPartitionInstance a H I →
      (HasPartition a H ↔
        ∃ T : AuditTree n,
          T.Valid (budgetAuditFamily a H) ∧ T.NonnegPay ∧ TreeImplementsFullEffort I T ∧
          T.expectedPay I Finset.univ ≤ (16 * (H : ℝ) ^ 2) / (8 * (H : ℝ) ^ 2 - 1)) := by
  refine ⟨⟨partitionInstance a H, partitionInstance_valid a H hH ha hsum⟩, ?_⟩
  intro I hI hPart
  set eps : ℝ := 1 / (4 * (H : ℝ) ^ 3)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have heps_pos : 0 < eps := by positivity
  have hden_pos : 0 < 8 * (H : ℝ) ^ 2 - 1 := by nlinarith
  set τ : ℝ := (16 * (H : ℝ) ^ 2) / (8 * (H : ℝ) ^ 2 - 1)
  have hτ_pos : 0 < τ := div_pos (by positivity) hden_pos
  have hci : ∀ i : Fin n, I.c i = eps * (a i : ℝ) := fun i => (hPart i).1
  have hpi : ∀ i : Fin n, I.p i = 1 := fun i => (hPart i).2.1
  have hqi : ∀ i : Fin n, I.q i = 1 - eps * (a i : ℝ) := fun i => (hPart i).2.2
  have hri : ∀ i : Fin n, I.rho i = 1 - eps * (a i : ℝ) := fun i => by
    simp [MultitaskInstance.rho, hpi i, hqi i]
  have hx0 : ∀ i : Fin n, 0 ≤ eps * (a i : ℝ) := fun i =>
    mul_nonneg (le_of_lt heps_pos) (Nat.cast_nonneg _)
  have hx1 : ∀ i : Fin n, eps * (a i : ℝ) ≤ 1 := fun i => by
    have hqnn := hI.2.1 i
    rw [hqi i] at hqnn; linarith
  have hFdc : IsDownwardClosed (budgetAuditFamily a H) := budgetAuditFamily_downwardClosed a H
  constructor
  · -- YES direction: HasPartition a H → ∃ valid T with E_K[t] ≤ τ
    rintro ⟨U, hU⟩
    set V : Finset (Fin n) := Finset.univ \ U
    have hdisj : Disjoint U V := Finset.disjoint_sdiff
    have hunion : U ∪ V = Finset.univ := by ext i; simp [V]
    have hV : ∑ i ∈ V, a i = H := by
      have htot := Finset.sum_union hdisj (f := a)
      rw [hunion, hsum, hU] at htot
      omega
    have hU_mem : U ∈ budgetAuditFamily a H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ U, le_of_eq hU⟩
    have hV_mem : V ∈ budgetAuditFamily a H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ V, le_of_eq hV⟩
    have hUV_ne : U ≠ V := by
      intro heq
      have hU_empty : U = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi
        have hVi : i ∈ V := heq ▸ hi
        exact (Finset.mem_sdiff.mp hVi).2 hi
      rw [hU_empty, Finset.sum_empty] at hU
      omega
    let w : Finset (Fin n) → ℝ := fun A => if A = U ∨ A = V then τ / 2 else 0
    have hsub2 : ({U, V} : Finset (Finset (Fin n))) ⊆ budgetAuditFamily a H := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact hU_mem
      · exact hV_mem
    have hsum2 : ∀ g : Finset (Fin n) → ℝ,
        ∑ A ∈ budgetAuditFamily a H, w A * g A = (τ / 2) * g U + (τ / 2) * g V := by
      intro g
      rw [← Finset.sum_subset hsub2]
      · rw [Finset.sum_pair hUV_ne]
        simp [w]
      · intro A _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [w, hnot.1, hnot.2]
    have hw_feas : MinPayLPFeasible I (budgetAuditFamily a H) w := by
      refine ⟨?_, ?_, ?_⟩
      · intro A; simp only [w]; split_ifs <;> linarith
      · intro A hA
        have hnot : A ∉ ({U, V} : Finset (Finset (Fin n))) := fun h => hA (hsub2 h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [w, hnot.1, hnot.2]
      · intro S
        rw [hsum2]
        set T₁ := U \ S
        set T₂ := V \ S
        have hTdisj : Disjoint T₁ T₂ :=
          Finset.disjoint_left.mpr fun i h1 h2 =>
            Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
        have hTunion : T₁ ∪ T₂ = Finset.univ \ S := by
          ext i; simp only [T₁, T₂, V, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        have hbonf : ∀ (W : Finset (Fin n)), (∑ i ∈ W, a i) ≤ H →
            (∑ i ∈ W, I.c i) ≤ (τ / 2) * (1 - ∏ i ∈ W, I.rho i) := by
          intro W hWH
          have hprod : ∏ i ∈ W, I.rho i = ∏ i ∈ W, (1 - eps * (a i : ℝ)) :=
            Finset.prod_congr rfl fun i _ => hri i
          have hsumW : ∑ i ∈ W, eps * (a i : ℝ) = eps * ((∑ i ∈ W, a i : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
          have hsumC : ∑ i ∈ W, I.c i = eps * ((∑ i ∈ W, a i : ℕ) : ℝ) := by
            rw [Finset.sum_congr rfl fun i _ => hci i, hsumW]
          have hbu := bonferroni_prod_upper W (fun i => eps * (a i : ℝ))
            (fun i _ => hx0 i) (fun i _ => hx1 i)
          rw [← hprod, hsumW] at hbu
          set sW : ℝ := ((∑ i ∈ W, a i : ℕ) : ℝ)
          have hsW_nn : 0 ≤ sW := Nat.cast_nonneg _
          have hsW_le : sW ≤ (H : ℝ) := Nat.cast_le.mpr hWH
          have hfactor : 1 - (1 / 2 : ℝ) * eps * sW ≥ (8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2) := by
            have h1 : (1 / 2 : ℝ) * eps * sW ≤ (1 / 2 : ℝ) * eps * (H : ℝ) :=
              mul_le_mul_of_nonneg_left hsW_le (by positivity)
            have h2 : (1 / 2 : ℝ) * eps * (H : ℝ) = 1 / (8 * (H : ℝ) ^ 2) := by
              simp only [eps]; field_simp [ne_of_gt hH_pos]; ring
            have h3 : 1 - 1 / (8 * (H : ℝ) ^ 2) = (8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2) := by
              field_simp [ne_of_gt hH_pos]
            linarith
          have hdet : eps * sW * ((8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2)) ≤ 1 - ∏ i ∈ W, I.rho i := by
            have hstep1 : eps * sW * (1 - (1 / 2 : ℝ) * eps * sW) ≤ 1 - ∏ i ∈ W, I.rho i := by
              nlinarith
            have hstep2 : eps * sW * ((8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2)) ≤
                eps * sW * (1 - (1 / 2 : ℝ) * eps * sW) :=
              mul_le_mul_of_nonneg_left hfactor (mul_nonneg (le_of_lt heps_pos) hsW_nn)
            exact le_trans hstep2 hstep1
          have hcancel : (τ / 2) * ((8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2)) = 1 := by
            simp only [τ]
            rw [div_div, div_mul_div_comm,
                div_eq_one_iff_eq (ne_of_gt (mul_pos (mul_pos hden_pos (by norm_num)) (by positivity)))]
            ring
          have hmul := mul_le_mul_of_nonneg_left hdet (show 0 ≤ τ / 2 by linarith)
          rw [hsumC]
          calc
            eps * sW = (τ / 2) * (eps * sW * ((8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2))) := by
              calc
                eps * sW = 1 * (eps * sW) := (one_mul _).symm
                _ = ((τ / 2) * ((8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2))) * (eps * sW) := by rw [hcancel]
                _ = (τ / 2) * (eps * sW * ((8 * (H : ℝ) ^ 2 - 1) / (8 * (H : ℝ) ^ 2))) := by ring
            _ ≤ (τ / 2) * (1 - ∏ i ∈ W, I.rho i) := hmul
        have hT1_le : ∑ i ∈ T₁, a i ≤ H := by
          calc ∑ i ∈ T₁, a i ≤ ∑ i ∈ U, a i := Finset.sum_le_sum_of_subset Finset.sdiff_subset
            _ = H := hU
        have hT2_le : ∑ i ∈ T₂, a i ≤ H := by
          calc ∑ i ∈ T₂, a i ≤ ∑ i ∈ V, a i := Finset.sum_le_sum_of_subset Finset.sdiff_subset
            _ = H := hV
        unfold MultitaskInstance.shirkCost
        rw [← hTunion, Finset.sum_union hTdisj]
        linarith [hbonf T₁ hT1_le, hbonf T₂ hT2_le]
    have hw_sum : ∑ A ∈ budgetAuditFamily a H, w A = τ := by
      have h1 := hsum2 (fun _ => 1)
      simp only [mul_one] at h1
      rw [h1]; ring
    obtain ⟨C, hCv, _, hCic, hCpay⟩ := minPayLP_to_aon hI hFdc w hw_feas
    obtain ⟨T, hTv, hTnn, _, hTpay, _⟩ := nonAdaptive_to_auditTree I (budgetAuditFamily a H) (fun _ => 0) C hI hFdc hCv
    refine ⟨T, hTv, hTnn, ?_, ?_⟩
    · intro S; rw [hTpay Finset.univ, hTpay S]; exact hCic S
    · rw [hTpay Finset.univ, hCpay, hw_sum]
  · -- NO direction (contrapositive): ∃ T with E_K[t] ≤ τ → HasPartition a H
    rintro ⟨T, hTv, hTnn, hTic, hTpay⟩
    by_contra hno
    obtain ⟨w, hwFeas, hwSum⟩ := adaptive_to_minPayLP hI hFdc T hTv hTnn hTic
    have hW_le : ∑ A ∈ budgetAuditFamily a H, w A ≤ τ := by linarith
    have hdet_upper : ∀ A ∈ budgetAuditFamily a H,
        1 - ∏ i ∈ A, I.rho i ≤ eps * ((H : ℝ) - 1) := by
      intro A hA
      have hAle : ∑ i ∈ A, a i ≤ H := (Finset.mem_filter.mp hA).2
      have hAne : ∑ i ∈ A, a i ≠ H := fun heq => hno ⟨A, heq⟩
      have hAlt : ∑ i ∈ A, a i ≤ H - 1 := by omega
      have hprod : ∏ i ∈ A, I.rho i = ∏ i ∈ A, (1 - eps * (a i : ℝ)) :=
        Finset.prod_congr rfl fun i _ => hri i
      have hwl := weierstrass_prod_lower A (fun i => eps * (a i : ℝ))
        (fun i _ => hx0 i) (fun i _ => hx1 i)
      rw [← hprod] at hwl
      have hsumA : ∑ i ∈ A, eps * (a i : ℝ) = eps * ((∑ i ∈ A, a i : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]; push_cast; rfl
      have hA_leR : ((∑ i ∈ A, a i : ℕ) : ℝ) ≤ (H : ℝ) - 1 := by
        have h1 : ((∑ i ∈ A, a i : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by exact_mod_cast hAlt
        have h2 : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hmul : eps * ((∑ i ∈ A, a i : ℕ) : ℝ) ≤ eps * ((H : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hA_leR (le_of_lt heps_pos)
      linarith
    have hic0 := hwFeas.2.2 ∅
    have hsh0 : I.shirkCost ∅ = 2 * (H : ℝ) * eps := by
      unfold MultitaskInstance.shirkCost
      simp only [Finset.sdiff_empty]
      rw [Finset.sum_congr rfl fun i _ => hci i, ← Finset.mul_sum]
      have hsumR : (∑ i : Fin n, (a i : ℝ)) = 2 * (H : ℝ) := by exact_mod_cast hsum
      rw [hsumR]; ring
    have hrhs_le :
        ∑ A ∈ budgetAuditFamily a H, w A * (1 - ∏ i ∈ A \ ∅, I.rho i) ≤
          τ * (eps * ((H : ℝ) - 1)) := by
      calc
        ∑ A ∈ budgetAuditFamily a H, w A * (1 - ∏ i ∈ A \ ∅, I.rho i)
            = ∑ A ∈ budgetAuditFamily a H, w A * (1 - ∏ i ∈ A, I.rho i) := by
              refine Finset.sum_congr rfl fun A _ => by simp
        _ ≤ ∑ A ∈ budgetAuditFamily a H, w A * (eps * ((H : ℝ) - 1)) :=
              Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hdet_upper A hA) (hwFeas.1 A)
        _ = (∑ A ∈ budgetAuditFamily a H, w A) * (eps * ((H : ℝ) - 1)) := by rw [← Finset.sum_mul]
        _ ≤ τ * (eps * ((H : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right hW_le (mul_nonneg (le_of_lt heps_pos) (by linarith))
    have h2H_le : 2 * (H : ℝ) ≤ τ * ((H : ℝ) - 1) := by
      have hprod_le : eps * (2 * (H : ℝ)) ≤ eps * (τ * ((H : ℝ) - 1)) := by linarith
      exact le_of_mul_le_mul_left hprod_le heps_pos
    have hcontra : 2 * (H : ℝ) * (8 * (H : ℝ) ^ 2 - 1) ≤ 16 * (H : ℝ) ^ 2 * ((H : ℝ) - 1) := by
      have hmul := mul_le_mul_of_nonneg_right h2H_le (le_of_lt hden_pos)
      have hsimp : τ * ((H : ℝ) - 1) * (8 * (H : ℝ) ^ 2 - 1) = 16 * (H : ℝ) ^ 2 * ((H : ℝ) - 1) := by
        calc
          τ * ((H : ℝ) - 1) * (8 * (H : ℝ) ^ 2 - 1)
              = (16 * (H : ℝ) ^ 2 / (8 * (H : ℝ) ^ 2 - 1) * (8 * (H : ℝ) ^ 2 - 1)) * ((H : ℝ) - 1) := by
                simp only [τ]; ring
          _ = 16 * (H : ℝ) ^ 2 * ((H : ℝ) - 1) := by
                rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      linarith
    nlinarith

end AuditedMultitask

end
