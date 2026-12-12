module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core
public import AuditedMultitask.PoSep
public import AuditedMultitask.PhaseBase

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 6: 3-Regime Anti-Bundling Phase Diagram, Unconditional Threshold & Reversal (Thm 2c + NV2)

Proves `MainTheorem2Spec (2c)` and `NonVacuitySpec (NV2)`:
- Normalized Bellman tree induction (`bellmanJ`, `bellmanI`) proving global optimality of
  1-task spot-auditing (`k1Cost`) over ALL randomized adaptive audit trees for:
  (i) Regime I (`1 ≤ p + q`, `pq / (1 - q) ≤ λ`), and
  (ii) Unconditional adaptive threshold (`pq / (p - q) ≤ λ`, all `0 < q < p < 1`).
- Regime II non-adaptive dual (`1 ≤ p + q`, `pq / (2 - p - q) ≤ λ`) via Binomial MLRP
  threshold reduction, `binomTail` Lipschitz bound, and Mod 5 `phasePotential_mono_highRel`.
- Strict Regime II adaptive fail-fast `k = 2` witness and Regime III non-adaptive `k = 2`
  AoN witness via empty-audit mixing (`B ≥ mc / (p - q)`).
- Bounded AoN batch size `K0` as `m → ∞` at fixed `λ > 0`.
- Low-reliability `(p, q) = (1/2, 1/4)` reversal witnesses (`m = 3, B = 12`): non-adaptive
  2-of-3 (`v = 4/3`, cost `≤ 80/11 < 22/3`) and depth-3 adaptive tree `T*` (`v = 12/5`,
  cost `≤ 696/85 < 42/5`), discharging both `MainTheorem2Spec (2c)` and `NonVacuitySpec (NV2)`.
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Normalized Bellman Tree Induction (Regime I & Unconditional Adaptive Threshold) -/

/-- Normalized Bellman potential `J(T) = λ D(T) + (p+λ)/(p-q) E_∅[t/B] - (q+λ)/(p-q) E_K[t/B]`. -/
noncomputable def bellmanJ {m : ℕ} (P : IdenticalParams) (B lam : ℝ) (T : AuditTree m) : ℝ :=
  lam * T.expectedAuditCost (P.toMultitask m) (fun _ => 1) Finset.univ +
    ((P.p + lam) / (P.p - P.q)) * (T.expectedPay (P.toMultitask m) ∅ / B) -
    ((P.q + lam) / (P.p - P.q)) * (T.expectedPay (P.toMultitask m) Finset.univ / B)

/-- Auxiliary Bellman invariant `I(T) = p J(T) - (p + λ) E_∅[t/B] + λ`. -/
noncomputable def bellmanI {m : ℕ} (P : IdenticalParams) (B lam : ℝ) (T : AuditTree m) : ℝ :=
  P.p * bellmanJ P B lam T - (P.p + lam) * (T.expectedPay (P.toMultitask m) ∅ / B) + lam

private lemma expectedAuditCost_const_scale {m : ℕ} (I : MultitaskInstance m) (v : ℝ)
    (S : Finset (Fin m)) :
    ∀ T : AuditTree m,
      T.expectedAuditCost I (fun _ => v) S = v * T.expectedAuditCost I (fun _ => 1) S
  | ⟨.leaf _, _⟩ => by simp [AuditTree.expectedAuditCost]
  | ⟨.query i, ch⟩ => by
      simp only [AuditTree.expectedAuditCost]
      rw [expectedAuditCost_const_scale I v S (ch true),
          expectedAuditCost_const_scale I v S (ch false)]
      ring
  | ⟨.chance _ w, ch⟩ => by
      simp only [AuditTree.expectedAuditCost, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [expectedAuditCost_const_scale I v S (ch j)]; ring

private lemma bellman_query_identities {m : ℕ} (P : IdenticalParams) (hP : P.Valid)
    (B lam : ℝ) (i : Fin m) (ch : Bool → AuditTree m) :
    let T : AuditTree m := ⟨.query i, ch⟩
    let u1 : ℝ := (ch true).expectedPay (P.toMultitask m) ∅ / B
    let u0 : ℝ := (ch false).expectedPay (P.toMultitask m) ∅ / B
    bellmanJ P B lam T =
      bellmanI P B lam (ch true) + (1 - P.p) * bellmanJ P B lam (ch false) +
        (P.p + lam) * u0 ∧
    bellmanI P B lam T =
      P.p * bellmanI P B lam (ch true) + P.p * (1 - P.p) * bellmanJ P B lam (ch false) +
        (P.p + lam) * (P.p + P.q - 1) * u0 + (lam - P.q * (P.p + lam) * u1) ∧
    bellmanI P B lam T =
      P.p * bellmanI P B lam (ch true) + (1 - P.p) * bellmanI P B lam (ch false) +
        P.q * (P.p + lam) * u0 + (P.p * lam - P.q * (P.p + lam) * u1) := by
  have hpq_ne : P.p - P.q ≠ 0 := ne_of_gt (sub_pos.mpr hP.2.2.1)
  have hD : AuditTree.expectedAuditCost (P.toMultitask m) (fun _ => 1) Finset.univ
        (⟨.query i, ch⟩ : AuditTree m) =
      1 + P.p * AuditTree.expectedAuditCost (P.toMultitask m) (fun _ => 1) Finset.univ (ch true) +
        (1 - P.p) * AuditTree.expectedAuditCost (P.toMultitask m) (fun _ => 1) Finset.univ (ch false) := by
    simp [AuditTree.expectedAuditCost, IdenticalParams.toMultitask, MultitaskInstance.succProb]
  have hEK : AuditTree.expectedPay (P.toMultitask m) Finset.univ (⟨.query i, ch⟩ : AuditTree m) / B =
      P.p * (AuditTree.expectedPay (P.toMultitask m) Finset.univ (ch true) / B) +
        (1 - P.p) * (AuditTree.expectedPay (P.toMultitask m) Finset.univ (ch false) / B) := by
    simp only [AuditTree.expectedPay, IdenticalParams.toMultitask, MultitaskInstance.succProb,
      Finset.mem_univ, ↓reduceIte]
    ring
  have hE0 : AuditTree.expectedPay (P.toMultitask m) ∅ (⟨.query i, ch⟩ : AuditTree m) / B =
      P.q * (AuditTree.expectedPay (P.toMultitask m) ∅ (ch true) / B) +
        (1 - P.q) * (AuditTree.expectedPay (P.toMultitask m) ∅ (ch false) / B) := by
    simp only [AuditTree.expectedPay, IdenticalParams.toMultitask, MultitaskInstance.succProb,
      Finset.notMem_empty, ↓reduceIte]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold bellmanI bellmanJ
    rw [hD, hEK, hE0]
    field_simp [hpq_ne]
    ring
  · unfold bellmanI bellmanJ
    rw [hD, hEK, hE0]
    field_simp [hpq_ne]
    ring
  · unfold bellmanI bellmanJ
    rw [hD, hEK, hE0]
    field_simp [hpq_ne]
    ring

/-- Unified Bellman tree induction proving `0 ≤ J(T) ∧ 0 ≤ I(T)` under either Regime I
    (`1 ≤ p + q ∧ pq / (1 - q) ≤ λ`) or the unconditional threshold (`pq / (p - q) ≤ λ`). -/
private lemma bellman_tree_nonneg {m : ℕ} (P : IdenticalParams) (hP : P.Valid)
    (hp1 : P.p < 1) (B lam : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hreg : (1 ≤ P.p + P.q ∧ P.p * P.q / (1 - P.q) ≤ lam) ∨ P.p * P.q / (P.p - P.q) ≤ lam) :
    ∀ (T : AuditTree m) (visited : Finset (Fin m)),
      T.ValidAt Finset.univ visited → T.BoundedPay B →
      0 ≤ bellmanJ P B lam T ∧ 0 ≤ bellmanI P B lam T
  | ⟨.leaf pay, f⟩, _, _, hb => by
      have hpq_ne : P.p - P.q ≠ 0 := ne_of_gt (sub_pos.mpr hP.2.2.1)
      have hu0 : 0 ≤ pay / B := div_nonneg hb.1 (le_of_lt hB)
      have hu1 : pay / B ≤ 1 := (div_le_one hB).mpr hb.2
      have hJ_val : bellmanJ P B lam ⟨.leaf pay, f⟩ = pay / B := by
        unfold bellmanJ
        simp only [AuditTree.expectedAuditCost, AuditTree.expectedPay]
        field_simp [hpq_ne]
        ring
      have hI_val : bellmanI P B lam ⟨.leaf pay, f⟩ = lam * (1 - pay / B) := by
        unfold bellmanI
        rw [hJ_val]
        simp only [AuditTree.expectedPay]
        ring
      rw [hJ_val, hI_val]
      exact ⟨hu0, mul_nonneg (le_of_lt hlam) (sub_nonneg.mpr hu1)⟩
  | ⟨.query i, ch⟩, visited, hval, hb => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      have ih1 := bellman_tree_nonneg P hP hp1 B lam hB hlam hreg (ch true) (insert i visited)
        hval.2.2.1 hb.1
      have ih0 := bellman_tree_nonneg P hP hp1 B lam hB hlam hreg (ch false) (insert i visited)
        hval.2.2.2 hb.2
      have hid := bellman_query_identities P hP B lam i ch
      have hIv : (P.toMultitask m).Valid := hP.toMultitask_valid m
      have hu0_nn : 0 ≤ AuditTree.expectedPay (P.toMultitask m) ∅ (ch false) / B :=
        div_nonneg (expectedPay_nonneg hIv ∅ (ch false) (insert i visited) hval.2.2.2 hb.2.nonnegPay)
          (le_of_lt hB)
      have hu1_le : AuditTree.expectedPay (P.toMultitask m) ∅ (ch true) / B ≤ 1 :=
        (div_le_one hB).mpr (expectedPay_le_bound hIv ∅ B (ch true) (insert i visited) hval.2.2.1 hb.1)
      have hp0 : 0 ≤ P.p := le_of_lt hP.p_pos
      have h1p0 : 0 ≤ 1 - P.p := by linarith
      have hq0 : 0 ≤ P.q := hP.2.1
      have hplam : 0 ≤ P.p + lam := by linarith
      constructor
      · rw [hid.1]
        have t1 : 0 ≤ (1 - P.p) * bellmanJ P B lam (ch false) := mul_nonneg h1p0 ih0.1
        have t2 : 0 ≤ (P.p + lam) * (AuditTree.expectedPay (P.toMultitask m) ∅ (ch false) / B) :=
          mul_nonneg hplam hu0_nn
        linarith [ih1.2]
      · rcases hreg with ⟨hpq1, hlam1⟩ | hlam2
        · rw [hid.2.1]
          have h1mq : 0 < 1 - P.q := by linarith [hP.2.2.1]
          have hcrit : P.p * P.q ≤ lam * (1 - P.q) := (div_le_iff₀ h1mq).mp hlam1
          have hrem : 0 ≤ lam - P.q * (P.p + lam) *
              (AuditTree.expectedPay (P.toMultitask m) ∅ (ch true) / B) := by
            have hqpl : 0 ≤ P.q * (P.p + lam) := mul_nonneg hq0 hplam
            have hmul := mul_le_mul_of_nonneg_left hu1_le hqpl
            linarith
          have t1 : 0 ≤ P.p * bellmanI P B lam (ch true) := mul_nonneg hp0 ih1.2
          have t2 : 0 ≤ P.p * (1 - P.p) * bellmanJ P B lam (ch false) :=
            mul_nonneg (mul_nonneg hp0 h1p0) ih0.1
          have t3 : 0 ≤ (P.p + lam) * (P.p + P.q - 1) *
              (AuditTree.expectedPay (P.toMultitask m) ∅ (ch false) / B) :=
            mul_nonneg (mul_nonneg hplam (by linarith)) hu0_nn
          linarith
        · rw [hid.2.2]
          have hpq : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
          have hcrit : P.p * P.q ≤ lam * (P.p - P.q) := (div_le_iff₀ hpq).mp hlam2
          have hrem : 0 ≤ P.p * lam - P.q * (P.p + lam) *
              (AuditTree.expectedPay (P.toMultitask m) ∅ (ch true) / B) := by
            have hqpl : 0 ≤ P.q * (P.p + lam) := mul_nonneg hq0 hplam
            have hmul := mul_le_mul_of_nonneg_left hu1_le hqpl
            linarith
          have t1 : 0 ≤ P.p * bellmanI P B lam (ch true) := mul_nonneg hp0 ih1.2
          have t2 : 0 ≤ (1 - P.p) * bellmanI P B lam (ch false) := mul_nonneg h1p0 ih0.2
          have t3 : 0 ≤ P.q * (P.p + lam) *
              (AuditTree.expectedPay (P.toMultitask m) ∅ (ch false) / B) :=
            mul_nonneg (mul_nonneg hq0 hplam) hu0_nn
          linarith
  | ⟨.chance n w, ch⟩, visited, hval, hb => by
      simp only [AuditTree.ValidAt] at hval
      simp only [AuditTree.BoundedPay] at hb
      have ih : ∀ j : Fin n, 0 ≤ bellmanJ P B lam (ch j) ∧ 0 ≤ bellmanI P B lam (ch j) :=
        fun j => bellman_tree_nonneg P hP hp1 B lam hB hlam hreg (ch j) visited (hval.2.2 j) (hb j)
      have hJ_ch : bellmanJ P B lam ⟨.chance n w, ch⟩ = ∑ j : Fin n, w j * bellmanJ P B lam (ch j) := by
        unfold bellmanJ
        simp only [AuditTree.expectedAuditCost, AuditTree.expectedPay, div_eq_mul_inv]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hI_ch : bellmanI P B lam ⟨.chance n w, ch⟩ = ∑ j : Fin n, w j * bellmanI P B lam (ch j) := by
        unfold bellmanI
        rw [hJ_ch]
        simp only [AuditTree.expectedPay, div_eq_mul_inv]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        have hlam_sum : lam = ∑ j : Fin n, w j * lam := by rw [← Finset.sum_mul, hval.2.1, one_mul]
        conv_lhs => arg 2; rw [hlam_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hJ_ch, hI_ch]
      exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hval.1 j) (ih j).1,
             Finset.sum_nonneg fun j _ => mul_nonneg (hval.1 j) (ih j).2⟩

/-- From `bellmanJ ≥ 0`, deduce `k1Cost ≤ totalTreeCost` for any full-effort-IC tree `T`. -/
theorem adaptive_k1_optimal_of_bellman {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hp1 : P.p < 1) (hv : 0 < v) (hB : 0 < B)
    (hreg : (1 ≤ P.p + P.q ∧ P.p * P.q / (1 - P.q) ≤ v / B) ∨
      P.p * P.q / (P.p - P.q) ≤ v / B)
    (T : AuditTree m) (hTv : T.Valid Finset.univ) (hTb : T.BoundedPay B)
    (hTic : TreeImplementsFullEffort (P.toMultitask m) T) :
    (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) ≤
      totalTreeCost (P.toMultitask m) (fun _ => v) T := by
  let lam : ℝ := v / B
  have hlam : 0 < lam := div_pos hv hB
  have hJ : 0 ≤ bellmanJ P B lam T :=
    (bellman_tree_nonneg P hP hp1 B lam hB hlam hreg T ∅ hTv hTb).1
  have hBJ : 0 ≤ B * bellmanJ P B lam T := mul_nonneg (le_of_lt hB) hJ
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hpq_pos : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
  have hpq_ne : P.p - P.q ≠ 0 := ne_of_gt hpq_pos
  have hident :
      totalTreeCost (P.toMultitask m) (fun _ => v) T -
        ((P.p + lam) / (P.p - P.q)) *
          (T.expectedPay (P.toMultitask m) Finset.univ - T.expectedPay (P.toMultitask m) ∅) =
      B * bellmanJ P B lam T := by
    unfold totalTreeCost bellmanJ
    rw [expectedAuditCost_const_scale]
    simp only [lam]
    field_simp [hB_ne, hpq_ne]
    ring
  have hic0 := hTic ∅
  have hshirk0 : (P.toMultitask m).shirkCost ∅ = (m : ℝ) * P.c := by
    simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
  rw [hshirk0] at hic0
  have hcoeff : 0 ≤ (P.p + lam) / (P.p - P.q) :=
    div_nonneg (by linarith [hP.p_pos]) (le_of_lt hpq_pos)
  have hmul := mul_le_mul_of_nonneg_left hic0 hcoeff
  have hrhs_eq : (P.p + lam) / (P.p - P.q) * ((m : ℝ) * P.c) =
      (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) := by simp only [lam]; ring
  linarith

/-! ### 2. Binomial MLRP Threshold & `binomTail` Lipschitz Helper Lemmas -/

/-- Exact Binomial MLRP adjacent-ratio inequality (`0 ≤ q ≤ p ≤ 1`). -/
private lemma binomPMF_mlrp_step (k j : ℕ) {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hj : j < k) :
    binomPMF k p j * binomPMF k q (j + 1) ≤ binomPMF k p (j + 1) * binomPMF k q j := by
  unfold binomPMF
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ, pow_succ, pow_succ]
  have hdiff :
      (Nat.choose k (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (k - (j + 1)) *
        ((Nat.choose k j : ℝ) * q ^ j * ((1 - q) ^ (k - (j + 1)) * (1 - q))) -
      (Nat.choose k j : ℝ) * p ^ j * ((1 - p) ^ (k - (j + 1)) * (1 - p)) *
        ((Nat.choose k (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (k - (j + 1))) =
      (Nat.choose k j : ℝ) * (Nat.choose k (j + 1) : ℝ) * p ^ j * q ^ j *
        (1 - p) ^ (k - (j + 1)) * (1 - q) ^ (k - (j + 1)) * (p - q) := by ring
  have hnn : 0 ≤ (Nat.choose k j : ℝ) * (Nat.choose k (j + 1) : ℝ) * p ^ j * q ^ j *
      (1 - p) ^ (k - (j + 1)) * (1 - q) ^ (k - (j + 1)) * (p - q) := by
    have hp0 : 0 ≤ p := le_trans hq0 hqp
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1q : 0 ≤ 1 - q := by linarith
    have hpq : 0 ≤ p - q := sub_nonneg.mpr hqp
    positivity
  linarith

/-- Any upward-closed predicate on `{0, ..., n}` admits a clean threshold `s ≤ n + 1`. -/
private lemma exists_upward_threshold (P : ℕ → Prop) :
    ∀ n : ℕ, (∀ j < n, P j → P (j + 1)) →
      ∃ s ≤ n + 1, (∀ j < s, j ≤ n → ¬ P j) ∧ (∀ j, s ≤ j → j ≤ n → P j)
  | 0, _ => by
      by_cases h0 : P 0
      · exact ⟨0, by omega, fun j hj => by omega, fun j _ hj => by rw [Nat.le_zero.mp hj]; exact h0⟩
      · exact ⟨1, le_refl 1, fun j hj _ => by rw [Nat.lt_one_iff.mp hj]; exact h0, fun j h1 h2 => by omega⟩
  | n + 1, hup => by
      rcases exists_upward_threshold P n (fun j hj => hup j (Nat.lt_succ_of_lt hj)) with
        ⟨s, hs, hlo, hhi⟩
      by_cases hsn : s ≤ n
      · refine ⟨s, by omega, fun j hjs _ => hlo j hjs (by omega), fun j hjs hjn => ?_⟩
        rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
        · exact hup n (Nat.lt_succ_self n) (hhi n hsn (le_refl n))
        · exact hhi j hjs (Nat.lt_succ_iff.mp hlt)
      · have hseq : s = n + 1 := by omega
        subst hseq
        by_cases hPn : P (n + 1)
        · refine ⟨n + 1, by omega, fun j hjs _ => hlo j hjs (by omega), fun j hjs hjn => ?_⟩
          have : j = n + 1 := by omega
          subst this; exact hPn
        · refine ⟨n + 2, le_refl _, fun j _ hjn => ?_, fun j h1 h2 => by omega⟩
          rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
          · exact hPn
          · exact hlo j hlt (Nat.lt_succ_iff.mp hlt)

/-- Five-line Lipschitz bound `F_k(p, s) - F_k(q, s) ≤ k (p - q)` (`0 ≤ q ≤ p ≤ 1`). -/
private lemma binomTail_sub_le (k : ℕ) :
    ∀ s ≤ k, ∀ {p q : ℝ}, 0 ≤ q → q ≤ p → p ≤ 1 →
      binomTail k p s - binomTail k q s ≤ (k : ℝ) * (p - q) := by
  induction k with
  | zero =>
      intro s hs p q _ _ _
      have hs0 : s = 0 := Nat.le_zero.mp hs
      subst hs0
      rw [binomTail_zero, binomTail_zero]; simp
  | succ k ih =>
      intro s hs p q hq0 hqp hp1
      by_cases hs0 : s = 0
      · subst hs0
        rw [binomTail_zero, binomTail_zero, sub_self]
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hqp)
      · by_cases hsk1 : s = k + 1
        · subst hsk1
          rw [binomTail_self, binomTail_self]
          have hpow : p ^ (k + 1) - q ^ (k + 1) =
              (p - q) * ∑ i ∈ Finset.range (k + 1), p ^ i * q ^ (k - i) := by
            clear ih hs hs0
            induction k with
            | zero => simp
            | succ r ihr =>
                rw [Finset.sum_range_succ]
                simp only [Nat.sub_self, pow_zero, mul_one]
                have ht : ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r + 1 - i) =
                    q * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  have hsub : r + 1 - i = (r - i) + 1 := by omega
                  rw [hsub, pow_succ]; ring
                rw [ht, mul_add]
                have hmul : (p - q) * (q * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i)) =
                    q * (p ^ (r + 1) - q ^ (r + 1)) := by rw [ihr]; ring
                rw [hmul, pow_succ, pow_succ]; ring
          rw [hpow]
          have hsum_le : ∑ i ∈ Finset.range (k + 1), p ^ i * q ^ (k - i) ≤ ((k + 1 : ℕ) : ℝ) := by
            calc
              _ ≤ ∑ _i ∈ Finset.range (k + 1), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hp0 : 0 ≤ p := le_trans hq0 hqp
                  have h1 : p ^ i ≤ 1 := pow_le_one₀ hp0 hp1
                  have h2 : q ^ (k - i) ≤ 1 := pow_le_one₀ hq0 (le_trans hqp hp1)
                  have h3 : 0 ≤ q ^ (k - i) := pow_nonneg hq0 _
                  nlinarith
              _ = ((k + 1 : ℕ) : ℝ) := by simp
          have hmul := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hqp)
          linarith
        · have hs1 : 1 ≤ s := by omega
          have hsk : s ≤ k := by omega
          rw [binomTail_pascal k s p hs1 hsk, binomTail_pascal k s q hs1 hsk]
          have h1 := ih (s - 1) (by omega) hq0 hqp hp1
          have h2 := ih s hsk hq0 hqp hp1
          have hgap : binomTail k q (s - 1) - binomTail k q s = binomPMF k q (s - 1) := by
            rw [binomTail_succ_add k q hs1 hsk]; ring
          have hb_le1 : binomPMF k q (s - 1) ≤ 1 := by
            have hsum1 : ∑ j ∈ Finset.range (k + 1), binomPMF k q j = 1 := by
              have h := add_pow q (1 - q) k
              have h1' : (q + (1 - q)) ^ k = 1 := by ring_nf
              rw [h1'] at h; rw [h]
              refine Finset.sum_congr rfl fun j _ => by unfold binomPMF; ring
            rw [← hsum1]
            refine Finset.single_le_sum (f := binomPMF k q) (fun j _ => ?_)
              (Finset.mem_range.mpr (by omega))
            unfold binomPMF
            have h1q : 0 ≤ 1 - q := by linarith
            positivity
          have hrew :
              (p * binomTail k p (s - 1) + (1 - p) * binomTail k p s) -
              (q * binomTail k q (s - 1) + (1 - q) * binomTail k q s) =
              p * (binomTail k p (s - 1) - binomTail k q (s - 1)) +
              (1 - p) * (binomTail k p s - binomTail k q s) +
              (p - q) * (binomTail k q (s - 1) - binomTail k q s) := by ring
          rw [hrew, hgap]
          have hp0 : 0 ≤ p := le_trans hq0 hqp
          have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
          have hpq0 : 0 ≤ p - q := sub_nonneg.mpr hqp
          push_cast
          nlinarith

/-- Per-subset non-adaptive dual inequality for any `|A| = k`, `u ∈ [0, 1]`, under Regime II. -/
private lemma nonAdapt_dual_subset_nonneg {k : ℕ} {p q lam : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hpq1 : 1 ≤ p + q)
    (hlam : p * q / (2 - p - q) ≤ lam)
    (u : ℕ → ℝ) (hu : ∀ j ≤ k, 0 ≤ u j ∧ u j ≤ 1) :
    0 ≤ lam * (k : ℝ) +
      ∑ j ∈ Finset.range (k + 1),
        (((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j) * u j := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hpq_pos : 0 < p - q := sub_pos.mpr hqp
  have h2pq_pos : 0 < 2 - p - q := by linarith
  have hlam0_pos : 0 < p * q / (2 - p - q) := div_pos (mul_pos hp0 hq0) h2pq_pos
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam0_pos hlam
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      binomPMF, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_self, mul_one]
    have hcoeff : (p + lam) / (p - q) - (q + lam) / (p - q) = 1 := by
      field_simp [ne_of_gt hpq_pos]; ring
    rw [hcoeff, one_mul]
    exact (hu 0 (le_refl 0)).1
  · by_cases hk1 : k = 1
    · subst hk1
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hb0 : ∀ x : ℝ, binomPMF 1 x 0 = 1 - x := fun x => by unfold binomPMF; simp
      have hb1 : ∀ x : ℝ, binomPMF 1 x 1 = x := fun x => by unfold binomPMF; simp
      rw [hb0 q, hb0 p, hb1 q, hb1 p]
      have hc0 : ((p + lam) / (p - q)) * (1 - q) - ((q + lam) / (p - q)) * (1 - p) = 1 + lam := by
        field_simp [ne_of_gt hpq_pos]; ring
      have hc1 : ((p + lam) / (p - q)) * q - ((q + lam) / (p - q)) * p = -lam := by
        field_simp [ne_of_gt hpq_pos]; ring
      rw [hc0, hc1]
      have hu0 := (hu 0 (by omega)).1
      have hu1 := (hu 1 (le_refl 1)).2
      push_cast
      nlinarith
    · have hk2 : 2 ≤ k := by omega
      let Ppred : ℕ → Prop := fun j => (p + lam) * binomPMF k q j ≤ (q + lam) * binomPMF k p j
      have hup : ∀ j < k, Ppred j → Ppred (j + 1) := by
        intro j hjk hjP
        simp only [Ppred] at hjP ⊢
        have hbp_pos : 0 < binomPMF k p j := by
          unfold binomPMF
          have hch : (0 : ℝ) < (Nat.choose k j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hjk))
          have h1p : 0 < 1 - p := sub_pos.mpr hp1
          positivity
        have hbp1_pos : 0 < binomPMF k p (j + 1) := by
          unfold binomPMF
          have hch : (0 : ℝ) < (Nat.choose k (j + 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_of_lt hjk))
          have h1p : 0 < 1 - p := sub_pos.mpr hp1
          positivity
        have hmlrp := binomPMF_mlrp_step k j (le_of_lt hq0) (le_of_lt hqp) (le_of_lt hp1) hjk
        have hmul1 : (p + lam) * binomPMF k q j * binomPMF k p (j + 1) ≤
            (q + lam) * binomPMF k p j * binomPMF k p (j + 1) :=
          mul_le_mul_of_nonneg_right hjP (le_of_lt hbp1_pos)
        have hmul2 : (p + lam) * (binomPMF k p j * binomPMF k q (j + 1)) ≤
            (p + lam) * (binomPMF k p (j + 1) * binomPMF k q j) :=
          mul_le_mul_of_nonneg_left hmlrp (by linarith)
        have hcomb : binomPMF k p j * ((p + lam) * binomPMF k q (j + 1)) ≤
            binomPMF k p j * ((q + lam) * binomPMF k p (j + 1)) := by linarith
        exact le_of_mul_le_mul_left hcomb hbp_pos
      rcases exists_upward_threshold Ppred k hup with ⟨s, hs_le, hlo, hhi⟩
      by_cases hsk1 : s = k + 1
      · subst hsk1
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1),
            (((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j) * u j := by
          refine Finset.sum_nonneg fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hnotP := hlo j (by omega) hjk
          simp only [Ppred, not_le] at hnotP
          have hcoeff_nn : 0 ≤ ((p + lam) / (p - q)) * binomPMF k q j -
              ((q + lam) / (p - q)) * binomPMF k p j := by
            have : ((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j =
                ((p + lam) * binomPMF k q j - (q + lam) * binomPMF k p j) / (p - q) := by ring
            rw [this]
            exact div_nonneg (by linarith) (le_of_lt hpq_pos)
          exact mul_nonneg hcoeff_nn (hu j hjk).1
        have hlk : 0 ≤ lam * (k : ℝ) := mul_nonneg (le_of_lt hlam_pos) (Nat.cast_nonneg k)
        linarith
      · have hsk : s ≤ k := by omega
        have hsplit : Finset.range (k + 1) = Finset.range s ∪ Finset.Icc s k := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range s) (Finset.Icc s k) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_range] at h1; simp only [Finset.mem_Icc] at h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hpart1 : 0 ≤ ∑ j ∈ Finset.range s,
            (((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j) * u j := by
          refine Finset.sum_nonneg fun j hj => ?_
          have hjs : j < s := Finset.mem_range.mp hj
          have hjk : j ≤ k := by omega
          have hnotP := hlo j hjs hjk
          simp only [Ppred, not_le] at hnotP
          have hcoeff_nn : 0 ≤ ((p + lam) / (p - q)) * binomPMF k q j -
              ((q + lam) / (p - q)) * binomPMF k p j := by
            have : ((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j =
                ((p + lam) * binomPMF k q j - (q + lam) * binomPMF k p j) / (p - q) := by ring
            rw [this]
            exact div_nonneg (by linarith) (le_of_lt hpq_pos)
          exact mul_nonneg hcoeff_nn (hu j hjk).1
        have hpart2 :
            ((p + lam) / (p - q)) * binomTail k q s - ((q + lam) / (p - q)) * binomTail k p s ≤
            ∑ j ∈ Finset.Icc s k,
              (((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j) * u j := by
          have htail_eq :
              ((p + lam) / (p - q)) * binomTail k q s - ((q + lam) / (p - q)) * binomTail k p s =
              ∑ j ∈ Finset.Icc s k,
                (((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j) := by
            unfold binomTail
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          rw [htail_eq]
          refine Finset.sum_le_sum fun j hj => ?_
          have hsj : s ≤ j := (Finset.mem_Icc.mp hj).1
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          have hP := hhi j hsj hjk
          simp only [Ppred] at hP
          have hcoeff_np : ((p + lam) / (p - q)) * binomPMF k q j -
              ((q + lam) / (p - q)) * binomPMF k p j ≤ 0 := by
            have : ((p + lam) / (p - q)) * binomPMF k q j - ((q + lam) / (p - q)) * binomPMF k p j =
                ((p + lam) * binomPMF k q j - (q + lam) * binomPMF k p j) / (p - q) := by ring
            rw [this]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpq_pos)
          have hu1 := (hu j hjk).2
          nlinarith
        let lam0 : ℝ := p * q / (2 - p - q)
        have hmono_lam :
            lam0 * (k : ℝ) + ((p + lam0) / (p - q)) * binomTail k q s -
              ((q + lam0) / (p - q)) * binomTail k p s ≤
            lam * (k : ℝ) + ((p + lam) / (p - q)) * binomTail k q s -
              ((q + lam) / (p - q)) * binomTail k p s := by
          have hdiff :
              (lam * (k : ℝ) + ((p + lam) / (p - q)) * binomTail k q s -
                ((q + lam) / (p - q)) * binomTail k p s) -
              (lam0 * (k : ℝ) + ((p + lam0) / (p - q)) * binomTail k q s -
                ((q + lam0) / (p - q)) * binomTail k p s) =
              (lam - lam0) * (((k : ℝ) * (p - q) - (binomTail k p s - binomTail k q s)) / (p - q)) := by
            field_simp [ne_of_gt hpq_pos]; ring
          have hlip := binomTail_sub_le k s hsk (le_of_lt hq0) (le_of_lt hqp) (le_of_lt hp1)
          have hnn : 0 ≤ (lam - lam0) *
              (((k : ℝ) * (p - q) - (binomTail k p s - binomTail k q s)) / (p - q)) :=
            mul_nonneg (sub_nonneg.mpr hlam) (div_nonneg (by linarith) (le_of_lt hpq_pos))
          linarith
        have hpsi_ident :
            lam0 * (k : ℝ) + ((p + lam0) / (p - q)) * binomTail k q s -
              ((q + lam0) / (p - q)) * binomTail k p s =
            (p * q * (2 - p) * (2 - q) / ((p - q) * (2 - p - q))) *
              (phasePotential k s p - phasePotential k s q) := by
          unfold phasePotential
          simp only [lam0]
          have hpne : p ≠ 0 := ne_of_gt hp0
          have hqne : q ≠ 0 := ne_of_gt hq0
          have h2p : 2 - p ≠ 0 := by linarith
          have h2q : 2 - q ≠ 0 := by linarith
          have hpqne : p - q ≠ 0 := ne_of_gt hpq_pos
          have h2pqne : 2 - p - q ≠ 0 := ne_of_gt h2pq_pos
          field_simp [hpne, hqne, h2p, h2q, hpqne, h2pqne]
          ring
        have hpsi_nn : 0 ≤ phasePotential k s p - phasePotential k s q :=
          sub_nonneg.mpr (phasePotential_mono_highRel hk2 hsk hq0 hqp hp1 hpq1)
        have hpref_nn : 0 ≤ p * q * (2 - p) * (2 - q) / ((p - q) * (2 - p - q)) := by
          have h2p : 0 < 2 - p := by linarith
          have h2q : 0 < 2 - q := by linarith
          positivity
        have hbase_nn : 0 ≤ lam0 * (k : ℝ) + ((p + lam0) / (p - q)) * binomTail k q s -
            ((q + lam0) / (p - q)) * binomTail k p s := by
          rw [hpsi_ident]
          exact mul_nonneg hpref_nn hpsi_nn
        linarith

private lemma obsProb_identical_pow {m : ℕ} (P : IdenticalParams) (S A Y : Finset (Fin m))
    (hYA : Y ⊆ A) (x : ℝ) (hx : ∀ i ∈ A, (P.toMultitask m).succProb S i = x) :
    (P.toMultitask m).obsProb S A Y = x ^ Y.card * (1 - x) ^ (A.card - Y.card) := by
  classical
  unfold MultitaskInstance.obsProb
  have hsplit : A = Y ∪ (A \ Y) := (Finset.union_sdiff_of_subset hYA).symm
  have hdisj : Disjoint Y (A \ Y) := Finset.disjoint_sdiff
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ i ∈ Y, (if i ∈ Y then (P.toMultitask m).succProb S i else 1 - (P.toMultitask m).succProb S i) =
      x ^ Y.card := by
    have hc : ∀ i ∈ Y,
        (if i ∈ Y then (P.toMultitask m).succProb S i else 1 - (P.toMultitask m).succProb S i) = x :=
      fun i hi => by simp [hi, hx i (hYA hi)]
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have h2 : ∏ i ∈ A \ Y, (if i ∈ Y then (P.toMultitask m).succProb S i else 1 - (P.toMultitask m).succProb S i) =
      (1 - x) ^ (A.card - Y.card) := by
    have hc : ∀ i ∈ A \ Y,
        (if i ∈ Y then (P.toMultitask m).succProb S i else 1 - (P.toMultitask m).succProb S i) = 1 - x :=
      fun i hi => by
        have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
        have hiY : i ∉ Y := (Finset.mem_sdiff.mp hi).2
        simp [hiY, hx i hiA]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_sdiff_of_subset hYA]
  rw [h1, h2]

/-- **Regime II Non-Adaptive Dual:** For `1 ≤ p + q` and `pq / (2 - p - q) ≤ λ`, EVERY
    non-adaptive contract of arbitrary batch size is weakly dominated by `k1Cost`. -/
theorem regime2_nonAdapt_lower {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hv : 0 < v) (hB : 0 < B)
    (hpq1 : 1 ≤ P.p + P.q) (hlam : P.p * P.q / (2 - P.p - P.q) ≤ v / B)
    (C : NonAdaptiveContract m) (hCv : C.Valid Finset.univ)
    (hCb : C.BoundedBy Finset.univ B) (hCic : C.ImplementsFullEffort (P.toMultitask m)) :
    (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) ≤
      totalNonAdaptCost (P.toMultitask m) (fun _ => v) C := by
  classical
  let lam : ℝ := v / B
  have hpq_pos : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
  have hpq_ne : P.p - P.q ≠ 0 := ne_of_gt hpq_pos
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hdual_nn :
      0 ≤ C.expectedAuditCost (fun _ => v) +
        ((P.p + lam) / (P.p - P.q)) * C.expectedPay (P.toMultitask m) ∅ -
        ((P.q + lam) / (P.p - P.q)) * C.expectedPay (P.toMultitask m) Finset.univ := by
    rw [nonAdaptive_expectedAuditCost_eq_sum_F (fun _ => v) hCv,
        nonAdaptive_expectedPay_eq_sum_F _ ∅ hCv,
        nonAdaptive_expectedPay_eq_sum_F _ Finset.univ hCv,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun A _ => ?_
    have hA_eq :
        C.μ A * ∑ _i ∈ A, v +
          ((P.p + lam) / (P.p - P.q)) *
            (C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb ∅ A Y * C.t A Y) -
          ((P.q + lam) / (P.p - P.q)) *
            (C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb Finset.univ A Y * C.t A Y) =
        C.μ A * B * (lam * (A.card : ℝ) +
          ∑ Y ∈ A.powerset,
            (((P.p + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb ∅ A Y -
             ((P.q + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb Finset.univ A Y) *
              (C.t A Y / B)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_add]
      have h1 : C.μ A * B * (lam * (A.card : ℝ)) = C.μ A * ((A.card : ℝ) * v) := by
        simp only [lam]; field_simp [hB_ne]
      have h2 :
          C.μ A * B *
            ∑ Y ∈ A.powerset,
              (((P.p + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb ∅ A Y -
               ((P.q + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb Finset.univ A Y) *
                (C.t A Y / B) =
          (P.p + lam) / (P.p - P.q) *
            (C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb ∅ A Y * C.t A Y) -
          (P.q + lam) / (P.p - P.q) *
            (C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb Finset.univ A Y * C.t A Y) := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun Y _ => by field_simp [hB_ne]
      rw [h1, h2]
      ring
    rw [hA_eq]
    refine mul_nonneg (mul_nonneg (hCv.1 A) (le_of_lt hB)) ?_
    let u : ℕ → ℝ := fun j =>
      (∑ Y ∈ A.powersetCard j, C.t A Y / B) / (Nat.choose A.card j : ℝ)
    have hbi : A.powerset = (Finset.range (A.card + 1)).biUnion (fun j => A.powersetCard j) := by
      ext Y
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun hY => ⟨Y.card, Nat.lt_succ_of_le (Finset.card_le_card hY), hY, rfl⟩,
             fun ⟨_, _, hY, _⟩ => hY⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (A.card + 1))) (fun j => A.powersetCard j) := by
      intro j₁ _ j₂ _ hne
      change Disjoint (A.powersetCard j₁) (A.powersetCard j₂)
      rw [Finset.disjoint_left]
      intro Y h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    have hsum_by_card :
        ∑ Y ∈ A.powerset,
          (((P.p + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb ∅ A Y -
           ((P.q + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb Finset.univ A Y) *
            (C.t A Y / B) =
        ∑ j ∈ Finset.range (A.card + 1),
          (((P.p + lam) / (P.p - P.q)) * binomPMF A.card P.q j -
           ((P.q + lam) / (P.p - P.q)) * binomPMF A.card P.p j) * u j := by
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch_ne : (Nat.choose A.card j : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hjle))
      have hterm : ∀ Y ∈ A.powersetCard j,
          (((P.p + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb ∅ A Y -
           ((P.q + lam) / (P.p - P.q)) * (P.toMultitask m).obsProb Finset.univ A Y) *
            (C.t A Y / B) =
          (((P.p + lam) / (P.p - P.q)) * (P.q ^ j * (1 - P.q) ^ (A.card - j)) -
           ((P.q + lam) / (P.p - P.q)) * (P.p ^ j * (1 - P.p) ^ (A.card - j))) *
            (C.t A Y / B) := by
        intro Y hY
        have hYA : Y ⊆ A := (Finset.mem_powersetCard.mp hY).1
        have hYc : Y.card = j := (Finset.mem_powersetCard.mp hY).2
        rw [obsProb_identical_pow P ∅ A Y hYA P.q
              (fun _ _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb]),
            obsProb_identical_pow P Finset.univ A Y hYA P.p
              (fun _ _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb]),
            hYc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hu_eq : ∑ Y ∈ A.powersetCard j, C.t A Y / B = (Nat.choose A.card j : ℝ) * u j := by
        simp only [u]; exact (mul_div_cancel₀ _ hch_ne).symm
      rw [hu_eq]
      unfold binomPMF; ring
    rw [hsum_by_card]
    refine nonAdapt_dual_subset_nonneg hq0 hP.2.2.1 hp1 hpq1 hlam u fun j hj => ?_
    have hch_pos : (0 : ℝ) < (Nat.choose A.card j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hj)
    have hcard : (A.powersetCard j).card = Nat.choose A.card j := Finset.card_powersetCard j A
    simp only [u]
    constructor
    · refine div_nonneg (Finset.sum_nonneg fun Y hY => ?_) (le_of_lt hch_pos)
      exact div_nonneg (hCv.2.2.2 A (Finset.mem_univ A) Y
        (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hY).1)) (le_of_lt hB)
    · refine (div_le_one hch_pos).mpr ?_
      calc
        ∑ Y ∈ A.powersetCard j, C.t A Y / B
            ≤ ∑ _Y ∈ A.powersetCard j, (1 : ℝ) :=
              Finset.sum_le_sum fun Y hY => (div_le_one hB).mpr
                (hCb A (Finset.mem_univ A) Y
                  (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hY).1))
        _ = (Nat.choose A.card j : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  have hident :
      totalNonAdaptCost (P.toMultitask m) (fun _ => v) C -
        ((P.p + lam) / (P.p - P.q)) *
          (C.expectedPay (P.toMultitask m) Finset.univ - C.expectedPay (P.toMultitask m) ∅) =
      C.expectedAuditCost (fun _ => v) +
        ((P.p + lam) / (P.p - P.q)) * C.expectedPay (P.toMultitask m) ∅ -
        ((P.q + lam) / (P.p - P.q)) * C.expectedPay (P.toMultitask m) Finset.univ := by
    unfold totalNonAdaptCost
    field_simp [hpq_ne]
    ring
  have hic0 := hCic ∅
  have hshirk0 : (P.toMultitask m).shirkCost ∅ = (m : ℝ) * P.c := by
    simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
  rw [hshirk0] at hic0
  have hcoeff : 0 ≤ (P.p + lam) / (P.p - P.q) :=
    div_nonneg (by linarith [hP.p_pos, div_pos hv hB]) (le_of_lt hpq_pos)
  have hmul := mul_le_mul_of_nonneg_left hic0 hcoeff
  have hrhs_eq : (P.p + lam) / (P.p - P.q) * ((m : ℝ) * P.c) =
      (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) := by simp only [lam]; ring
  linarith

/-! ### 3. Strict Regime II/III Primal Witnesses & Bounded AoN Batch Size `K0` -/

private lemma failFastListTree_boundedPay {m : ℕ} {pay B : ℝ} (h0 : 0 ≤ pay) (hB : pay ≤ B) :
    ∀ l : List (Fin m), (failFastListTree l pay).BoundedPay B
  | [] => ⟨h0, hB⟩
  | _ :: rest => by
      simp only [failFastListTree, AuditTree.query, AuditTree.leaf, AuditTree.BoundedPay,
        Bool.cond_true, Bool.cond_false]
      exact ⟨failFastListTree_boundedPay h0 hB rest, le_refl 0, le_trans h0 hB⟩

/-- Helper: product of `succProb` on a 2-subset `A` equals `p^2 * ρ^|A \ S|`. -/
private lemma prod_succProb_card_two {m : ℕ} {P : IdenticalParams} (hP : P.Valid)
    (S A : Finset (Fin m)) (hA : A.card = 2) :
    ∏ i ∈ A, (P.toMultitask m).succProb S i = P.p ^ 2 * P.rho ^ (A \ S).card := by
  classical
  have hsplit : A = (A ∩ S) ∪ (A \ S) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (A ∩ S) (A \ S) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ i ∈ A ∩ S, (P.toMultitask m).succProb S i = P.p ^ (A ∩ S).card := by
    have hc : ∀ i ∈ A ∩ S, (P.toMultitask m).succProb S i = P.p := fun i hi => by
      simp [IdenticalParams.toMultitask, MultitaskInstance.succProb, (Finset.mem_inter.mp hi).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have h2 : ∏ i ∈ A \ S, (P.toMultitask m).succProb S i =
      P.p ^ (A \ S).card * P.rho ^ (A \ S).card := by
    have hq : P.q = P.p * P.rho := by
      unfold IdenticalParams.rho
      have hpne : P.p ≠ 0 := ne_of_gt hP.p_pos
      field_simp [hpne]
    have hc : ∀ i ∈ A \ S, (P.toMultitask m).succProb S i = P.p * P.rho := fun i hi => by
      simp [IdenticalParams.toMultitask, MultitaskInstance.succProb, (Finset.mem_sdiff.mp hi).2, hq]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, mul_pow]
  rw [h1, h2, ← mul_assoc, ← pow_add, Finset.card_inter_add_card_sdiff, hA]

/-- Helper: uniform 2-subset IC lower bound for `α B p^2 = mc p^2 / (p^2 - q^2)`. -/
private lemma uniform_pair_ic_lower {m : ℕ} {P : IdenticalParams} (hP : P.Valid)
    (hm2 : 2 ≤ m) (S : Finset (Fin m)) :
    (P.toMultitask m).shirkCost S ≤
      (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / (Nat.choose m 2 : ℝ)) *
        ∑ A ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
          (1 - P.rho ^ (A \ S).card) := by
  let F2 := Finset.powersetCard 2 (Finset.univ : Finset (Fin m))
  let N : ℝ := (Nat.choose m 2 : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hm2)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hp2q2_pos : 0 < P.p ^ 2 - P.q ^ 2 := by
    have : P.p ^ 2 - P.q ^ 2 = (P.p + P.q) * (P.p - P.q) := by ring
    rw [this]; exact mul_pos (by linarith [hP.p_pos, hP.2.1]) (sub_pos.mpr hP.2.2.1)
  have hp2q2_ne : P.p ^ 2 - P.q ^ 2 ≠ 0 := ne_of_gt hp2q2_pos
  have hchord :
      ((1 - P.rho ^ 2) / 2) * ∑ A ∈ F2, ((A \ S).card : ℝ) ≤
      ∑ A ∈ F2, (1 - P.rho ^ (A \ S).card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A hA => ?_
    have hcardA : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    have hle : (A \ S).card ≤ 2 := hcardA ▸ Finset.card_le_card Finset.sdiff_subset
    have hc := chord_one_sub_pow hle hP.rho_nonneg (le_of_lt hP.rho_lt_one)
    push_cast at hc
    linarith
  have hdc : ∑ A ∈ F2, ((A \ S).card : ℝ) = ((Finset.univ \ S).card : ℝ) * 2 * N / (m : ℝ) := by
    have h := sum_card_sdiff_powersetCard (k := 2) S (by omega) hm2
    push_cast at h
    exact (eq_div_iff hm_ne).mpr h
  have hpref_nn : 0 ≤ ((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N := by
    have h1 : 0 ≤ (m : ℝ) * P.c * P.p ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hP.1)) (sq_nonneg P.p)
    exact div_nonneg (div_nonneg h1 (le_of_lt hp2q2_pos)) (le_of_lt hN_pos)
  have hmul := mul_le_mul_of_nonneg_left hchord hpref_nn
  rw [hdc] at hmul
  have hshirk : (P.toMultitask m).shirkCost S = ((Finset.univ \ S).card : ℝ) * P.c := by
    simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
  rw [hshirk]
  have hrho2 : P.p ^ 2 * (1 - P.rho ^ 2) = P.p ^ 2 - P.q ^ 2 := by
    unfold IdenticalParams.rho
    have hpne : P.p ≠ 0 := ne_of_gt hP.p_pos
    field_simp [hpne]
  have hsimp :
      (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) *
        (((1 - P.rho ^ 2) / 2) * (((Finset.univ \ S).card : ℝ) * 2 * N / (m : ℝ))) =
      ((Finset.univ \ S).card : ℝ) * P.c := by
    have h1 :
        (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) *
          (((1 - P.rho ^ 2) / 2) * (((Finset.univ \ S).card : ℝ) * 2 * N / (m : ℝ))) =
        ((Finset.univ \ S).card : ℝ) * P.c * (P.p ^ 2 * (1 - P.rho ^ 2)) / (P.p ^ 2 - P.q ^ 2) := by
      field_simp [hp2q2_ne, hN_ne, hm_ne]
    rw [h1, hrho2]
    field_simp [hp2q2_ne]
  linarith

/-- **Regime II Strict Adaptive Fail-Fast `k = 2` Witness:** Empty-audit mixing with uniform
    fail-fast pairs strictly beats `k1Cost` whenever `1 ≤ p + q` and `λ < pq / (1 - q)`. -/
theorem regime2_adaptive_strict_witness {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hm2 : 2 ≤ m) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hv : 0 < v)
    (hB_lb : (m : ℝ) * P.c / (P.p - P.q) ≤ B)
    (hpq1 : 1 ≤ P.p + P.q) (hlam_lt : v / B < P.p * P.q / (1 - P.q)) :
    ∃ T : AuditTree m,
      T.Valid (uniformAuditFamily m 2) ∧ T.BoundedPay B ∧
      TreeImplementsFullEffort (P.toMultitask m) T ∧
      totalTreeCost (P.toMultitask m) (fun _ => v) T <
        (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) := by
  classical
  let F2 := Finset.powersetCard 2 (Finset.univ : Finset (Fin m))
  let N : ℝ := (Nat.choose m 2 : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hm2)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hcard_F2 : F2.card = Nat.choose m 2 := by
    simp [F2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq_pos : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
  have hB_pos : 0 < B := lt_of_lt_of_le (div_pos (mul_pos hm_pos hP.1) hpq_pos) hB_lb
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  have hp2q2_ge : P.p - P.q ≤ P.p ^ 2 - P.q ^ 2 := by
    have : P.p ^ 2 - P.q ^ 2 = (P.p + P.q) * (P.p - P.q) := by ring
    nlinarith
  have hp2q2_pos : 0 < P.p ^ 2 - P.q ^ 2 := lt_of_lt_of_le hpq_pos hp2q2_ge
  have hp2q2_ne : P.p ^ 2 - P.q ^ 2 ≠ 0 := ne_of_gt hp2q2_pos
  let α : ℝ := (m : ℝ) * P.c / (B * (P.p ^ 2 - P.q ^ 2))
  have hα_pos : 0 < α := div_pos (mul_pos hm_pos hP.1) (mul_pos hB_pos hp2q2_pos)
  have hα_le1 : α ≤ 1 := by
    simp only [α]
    refine (div_le_one (mul_pos hB_pos hp2q2_pos)).mpr ?_
    have h1 : (m : ℝ) * P.c ≤ B * (P.p - P.q) := (div_le_iff₀ hpq_pos).mp hB_lb
    nlinarith
  let e : Fin F2.card ≃ F2 := (F2.equivFin).symm
  let w : Fin (F2.card + 1) → ℝ := Fin.lastCases (1 - α) (fun _ => α / N)
  let br : Fin (F2.card + 1) → AuditTree m :=
    Fin.lastCases (AuditTree.leaf 0) (fun j => failFastListTree (e j).1.toList B)
  let T : AuditTree m := AuditTree.chance (F2.card + 1) w br
  have hT_pay : ∀ S : Finset (Fin m),
      T.expectedPay (P.toMultitask m) S =
        (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) *
          ∑ A ∈ F2, P.rho ^ (A \ S).card := by
    intro S
    simp only [T, AuditTree.chance, AuditTree.expectedPay]
    rw [Fin.sum_univ_castSucc]
    simp only [w, br, Fin.lastCases_castSucc, Fin.lastCases_last, AuditTree.leaf,
      AuditTree.expectedPay, mul_zero, add_zero]
    have hbr : ∀ j : Fin F2.card,
        (α / N) * (failFastListTree (e j).1.toList B).expectedPay (P.toMultitask m) S =
          (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) * P.rho ^ ((e j).1 \ S).card := by
      intro j
      rw [failFastListTree_expectedPay (P.toMultitask m) S B (e j).1.toList (Finset.nodup_toList _),
          Finset.toList_toFinset,
          prod_succProb_card_two hP S (e j).1 (Finset.mem_powersetCard.mp (e j).2).2]
      simp only [α]
      field_simp [hB_ne, hp2q2_ne, hN_ne]
    simp_rw [hbr]
    rw [Equiv.sum_comp e (fun A : F2 =>
          (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) * P.rho ^ (A.1 \ S).card),
        Finset.sum_coe_sort F2 (fun A =>
          (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) * P.rho ^ (A \ S).card),
        ← Finset.mul_sum]
  have hT_pay_univ : T.expectedPay (P.toMultitask m) Finset.univ =
      (m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2) := by
    rw [hT_pay Finset.univ]
    have h0 : ∀ A ∈ F2, P.rho ^ (A \ Finset.univ).card = 1 := fun A _ => by
      have hs : A \ Finset.univ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ A)
      rw [hs, Finset.card_empty, pow_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const, hcard_F2, nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ _ hN_ne
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp only [T, AuditTree.Valid, AuditTree.chance, AuditTree.ValidAt]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [w, Fin.lastCases_last]; linarith
      · intro _; simp only [w, Fin.lastCases_castSucc]; exact div_nonneg (le_of_lt hα_pos) (le_of_lt hN_pos)
    · rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hcard_F2]
      have hmul : N * (α / N) = α := mul_div_cancel₀ α hN_ne
      change N * (α / N) + (1 - α) = 1
      linarith
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [br, AuditTree.leaf, AuditTree.ValidAt]
      · intro i
        simp only [br, Fin.lastCases_castSucc]
        refine failFastListTree_validAt (uniformAuditFamily_downwardClosed m 2) B
          (e i).1.toList ∅ (Finset.nodup_toList _) (by simp) ?_
        simp only [Finset.empty_union, Finset.toList_toFinset, uniformAuditFamily,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_of_eq (Finset.mem_powersetCard.mp (e i).2).2
  · simp only [T, AuditTree.chance, AuditTree.BoundedPay]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [br, AuditTree.leaf, AuditTree.BoundedPay, le_of_lt hB_pos]
    · intro i
      simp only [br, Fin.lastCases_castSucc]
      exact failFastListTree_boundedPay (le_of_lt hB_pos) (le_refl B) _
  · intro S
    rw [hT_pay_univ, hT_pay S]
    have hdiff :
        (m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2) -
          (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) * ∑ A ∈ F2, P.rho ^ (A \ S).card =
        (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) *
          ∑ A ∈ F2, (1 - P.rho ^ (A \ S).card) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_F2, nsmul_eq_mul, mul_one, mul_sub]
      congr 1
      exact (div_mul_cancel₀ _ hN_ne).symm
    rw [hdiff]
    exact uniform_pair_ic_lower hP hm2 S
  · have hT_audit : T.expectedAuditCost (P.toMultitask m) (fun _ => v) Finset.univ =
        (m : ℝ) * P.c * ((v / B) * (1 + P.p)) / (P.p ^ 2 - P.q ^ 2) := by
      simp only [T, AuditTree.chance, AuditTree.expectedAuditCost]
      rw [Fin.sum_univ_castSucc]
      simp only [w, br, Fin.lastCases_castSucc, Fin.lastCases_last, AuditTree.leaf,
        AuditTree.expectedAuditCost, mul_zero, add_zero]
      have hbr : ∀ j : Fin F2.card,
          (α / N) * (failFastListTree (e j).1.toList B).expectedAuditCost
            (P.toMultitask m) (fun _ => v) Finset.univ =
          (α / N) * (v * (1 + P.p)) := by
        intro j
        rw [failFastListTree_expectedAuditCost_identical P v B (e j).1.toList]
        have hlen : (e j).1.toList.length = 2 := by
          rw [Finset.length_toList]; exact (Finset.mem_powersetCard.mp (e j).2).2
        rw [hlen, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      simp_rw [hbr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_F2]
      have hmul : N * (α / N * (v * (1 + P.p))) = α * (v * (1 + P.p)) := by
        field_simp [hN_ne]
      change N * (α / N * (v * (1 + P.p))) = _
      rw [hmul]
      simp only [α]
      field_simp [hB_ne, hp2q2_ne]
    unfold totalTreeCost
    rw [hT_pay_univ, hT_audit, ← add_div]
    have hk1_rew : (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) =
        (m : ℝ) * P.c * ((P.p + v / B) * (P.p + P.q)) / (P.p ^ 2 - P.q ^ 2) := by
      have hfac : P.p ^ 2 - P.q ^ 2 = (P.p + P.q) * (P.p - P.q) := by ring
      rw [hfac]
      have hppq : P.p + P.q ≠ 0 := by linarith
      field_simp [ne_of_gt hpq_pos, hppq]
    rw [hk1_rew, div_lt_div_iff_of_pos_right hp2q2_pos]
    have h1mq : 0 < 1 - P.q := by linarith [hP.2.2.1]
    have hcrit : (v / B) * (1 - P.q) < P.p * P.q := (lt_div_iff₀ h1mq).mp hlam_lt
    have hmc_pos : 0 < (m : ℝ) * P.c := mul_pos hm_pos hP.1
    nlinarith

/-- **Regime III Strict Non-Adaptive `k = 2` AoN Witness:** Empty-audit mixing with uniform
    non-adaptive AoN pairs strictly beats `k1Cost` whenever `1 ≤ p + q` and `λ < pq / (2 - p - q)`. -/
theorem regime3_nonAdapt_strict_witness {m : ℕ} {P : IdenticalParams} {v B : ℝ}
    (hP : P.Valid) (hm2 : 2 ≤ m) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hv : 0 < v)
    (hB_lb : (m : ℝ) * P.c / (P.p - P.q) ≤ B)
    (hpq1 : 1 ≤ P.p + P.q) (hlam_lt : v / B < P.p * P.q / (2 - P.p - P.q)) :
    ∃ C : NonAdaptiveContract m,
      C.Valid (uniformAuditFamily m 2) ∧ C.IsAoN (uniformAuditFamily m 2) ∧
      C.BoundedBy (uniformAuditFamily m 2) B ∧ C.ImplementsFullEffort (P.toMultitask m) ∧
      totalNonAdaptCost (P.toMultitask m) (fun _ => v) C <
        (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) := by
  classical
  let F2 := Finset.powersetCard 2 (Finset.univ : Finset (Fin m))
  let N : ℝ := (Nat.choose m 2 : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hm2)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hcard_F2 : F2.card = Nat.choose m 2 := by
    simp [F2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq_pos : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
  have hB_pos : 0 < B := lt_of_lt_of_le (div_pos (mul_pos hm_pos hP.1) hpq_pos) hB_lb
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  have hp2q2_ge : P.p - P.q ≤ P.p ^ 2 - P.q ^ 2 := by
    have : P.p ^ 2 - P.q ^ 2 = (P.p + P.q) * (P.p - P.q) := by ring
    nlinarith
  have hp2q2_pos : 0 < P.p ^ 2 - P.q ^ 2 := lt_of_lt_of_le hpq_pos hp2q2_ge
  have hp2q2_ne : P.p ^ 2 - P.q ^ 2 ≠ 0 := ne_of_gt hp2q2_pos
  let α : ℝ := (m : ℝ) * P.c / (B * (P.p ^ 2 - P.q ^ 2))
  have hα_pos : 0 < α := div_pos (mul_pos hm_pos hP.1) (mul_pos hB_pos hp2q2_pos)
  have hα_le1 : α ≤ 1 := by
    simp only [α]
    refine (div_le_one (mul_pos hB_pos hp2q2_pos)).mpr ?_
    have h1 : (m : ℝ) * P.c ≤ B * (P.p - P.q) := (div_le_iff₀ hpq_pos).mp hB_lb
    nlinarith
  let C : NonAdaptiveContract m :=
    { μ := fun A => if A = ∅ then 1 - α else if A.card = 2 then α / N else 0
      t := fun A Y => if A.card = 2 ∧ Y = A then B else 0 }
  have hfil2 : (uniformAuditFamily m 2).filter (fun A => A.card = 2) = F2 := by
    ext A
    simp only [Finset.mem_filter, uniformAuditFamily, Finset.mem_univ, true_and,
      F2, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨le_of_eq h, h⟩⟩
  have hCval : C.Valid (uniformAuditFamily m 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A; simp only [C]; split_ifs
      · linarith
      · exact div_nonneg (le_of_lt hα_pos) (le_of_lt hN_pos)
      · exact le_refl 0
    · intro A hAF
      simp only [C]; split_ifs with h0 h2
      · exfalso; apply hAF; simp [uniformAuditFamily, h0]
      · exfalso; apply hAF; simp [uniformAuditFamily, h2]
      · rfl
    · have hsplit : ∑ A ∈ uniformAuditFamily m 2, C.μ A =
          (1 - α) + ∑ A ∈ F2, (α / N) := by
        have hrew : ∀ A ∈ uniformAuditFamily m 2,
            C.μ A = (if A = ∅ then 1 - α else 0) + (if A.card = 2 then α / N else 0) := by
          intro A _
          simp only [C]
          by_cases h0 : A = ∅
          · subst h0; simp
          · simp [h0]
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single ∅]
          · simp
          · intro A _ hne; simp [hne]
          · intro h; exact absurd (by simp [uniformAuditFamily]) h
        · rw [← Finset.sum_filter, hfil2]
      rw [hsplit, Finset.sum_const, hcard_F2, nsmul_eq_mul]
      have hmul : N * (α / N) = α := mul_div_cancel₀ α hN_ne
      change (1 - α) + N * (α / N) = 1
      linarith
    · intro _ _ _ _; simp only [C]; split_ifs
      · exact le_of_lt hB_pos
      · exact le_refl 0
  have hC_pay : ∀ S : Finset (Fin m),
      C.expectedPay (P.toMultitask m) S =
        (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) *
          ∑ A ∈ F2, P.rho ^ (A \ S).card := by
    intro S
    rw [nonAdaptive_expectedPay_eq_sum_F _ S hCval]
    have hrew : ∀ A ∈ uniformAuditFamily m 2,
        C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * C.t A Y =
        if A.card = 2 then
          (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) * P.rho ^ (A \ S).card
        else 0 := by
      intro A _
      by_cases h2 : A.card = 2
      · have hne0 : A ≠ ∅ := by intro h; rw [h] at h2; simp at h2
        simp only [h2, ↓reduceIte, C, hne0, true_and]
        have hinner : ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * (if Y = A then B else 0) =
            (P.toMultitask m).obsProb S A A * B := by
          rw [Finset.sum_eq_single A]
          · simp
          · intro Y _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl A)) h
        rw [hinner]
        have hobsA : (P.toMultitask m).obsProb S A A = P.p ^ 2 * P.rho ^ (A \ S).card := by
          unfold MultitaskInstance.obsProb
          have hc : ∀ i ∈ A,
              (if i ∈ A then (P.toMultitask m).succProb S i else 1 - (P.toMultitask m).succProb S i) =
              (P.toMultitask m).succProb S i := fun i hi => by simp [hi]
          rw [Finset.prod_congr rfl hc, prod_succProb_card_two hP S A h2]
        rw [hobsA]
        simp only [α]
        field_simp [hB_ne, hp2q2_ne, hN_ne]
      · simp only [h2, ↓reduceIte, C, false_and, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, hfil2, ← Finset.mul_sum]
  have hC_pay_univ : C.expectedPay (P.toMultitask m) Finset.univ =
      (m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2) := by
    rw [hC_pay Finset.univ]
    have h0 : ∀ A ∈ F2, P.rho ^ (A \ Finset.univ).card = 1 := fun A _ => by
      have hs : A \ Finset.univ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ A)
      rw [hs, Finset.card_empty, pow_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const, hcard_F2, nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ _ hN_ne
  refine ⟨C, hCval, ?_, ?_, ?_, ?_⟩
  · intro _ _ Y _ hne; simp [C, hne]
  · intro _ _ _ _; simp only [C]; split_ifs
    · exact le_refl B
    · exact le_of_lt hB_pos
  · intro S
    rw [hC_pay_univ, hC_pay S]
    have hdiff :
        (m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2) -
          (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) * ∑ A ∈ F2, P.rho ^ (A \ S).card =
        (((m : ℝ) * P.c * P.p ^ 2 / (P.p ^ 2 - P.q ^ 2)) / N) *
          ∑ A ∈ F2, (1 - P.rho ^ (A \ S).card) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_F2, nsmul_eq_mul, mul_one, mul_sub]
      congr 1
      exact (div_mul_cancel₀ _ hN_ne).symm
    rw [hdiff]
    exact uniform_pair_ic_lower hP hm2 S
  · have hC_audit : C.expectedAuditCost (fun _ => v) =
        (m : ℝ) * P.c * (2 * (v / B)) / (P.p ^ 2 - P.q ^ 2) := by
      rw [nonAdaptive_expectedAuditCost_eq_sum_F (fun _ => v) hCval]
      have hrew : ∀ A ∈ uniformAuditFamily m 2,
          C.μ A * ∑ _i ∈ A, v = if A.card = 2 then (α / N) * (2 * v) else 0 := by
        intro A _
        by_cases h2 : A.card = 2
        · have hne0 : A ≠ ∅ := by intro h; rw [h] at h2; simp at h2
          simp only [h2, ↓reduceIte, C, hne0, Finset.sum_const, nsmul_eq_mul]
          push_cast; ring
        · by_cases h0 : A = ∅
          · subst h0; simp
          · simp [C, h0, h2]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, hfil2, Finset.sum_const, hcard_F2,
          nsmul_eq_mul]
      have hmul : N * (α / N * (2 * v)) = α * (2 * v) := by field_simp [hN_ne]
      change N * (α / N * (2 * v)) = _
      rw [hmul]
      simp only [α]
      field_simp [hB_ne, hp2q2_ne]
    unfold totalNonAdaptCost
    rw [hC_pay_univ, hC_audit, ← add_div]
    have hk1_rew : (m : ℝ) * P.c * (P.p + v / B) / (P.p - P.q) =
        (m : ℝ) * P.c * ((P.p + v / B) * (P.p + P.q)) / (P.p ^ 2 - P.q ^ 2) := by
      have hfac : P.p ^ 2 - P.q ^ 2 = (P.p + P.q) * (P.p - P.q) := by ring
      rw [hfac]
      have hppq : P.p + P.q ≠ 0 := by linarith
      field_simp [ne_of_gt hpq_pos, hppq]
    rw [hk1_rew, div_lt_div_iff_of_pos_right hp2q2_pos]
    have h2pq : 0 < 2 - P.p - P.q := by linarith
    have hcrit : (v / B) * (2 - P.p - P.q) < P.p * P.q := (lt_div_iff₀ h2pq).mp hlam_lt
    have hmc_pos : 0 < (m : ℝ) * P.c := mul_pos hm_pos hP.1
    nlinarith

/-- **Bounded AoN Batch Size `K0`:** At fixed `λ > 0`, sufficiently large AoN batch size `k ≥ K0`
    is strictly beaten by 1-task spot auditing (`k = 1`) for all `m ≥ k`. -/
theorem aon_bounded_batch_size {P : IdenticalParams} {lam : ℝ}
    (hP : P.Valid) (hq0 : 0 < P.q) (hp1 : P.p < 1) (hlam : 0 < lam) :
    ∃ K0 : ℕ, ∀ (m k : ℕ), K0 ≤ k → k ≤ m →
      (m : ℝ) * P.c * (P.p + lam) / (P.p - P.q) <
        (m : ℝ) * P.c * (P.p ^ k + lam * (k : ℝ)) / (P.p ^ k - P.q ^ k) := by
  have hpq_pos : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
  let K0 : ℕ := max 1 (Nat.floor ((P.p + lam) / (lam * (P.p - P.q))) + 1)
  refine ⟨K0, fun m k hkK hkm => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hkK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmc_pos : 0 < (m : ℝ) * P.c := mul_pos hm_pos hP.1
  have hpkq_pos : 0 < P.p ^ k - P.q ^ k :=
    sub_pos.mpr (pow_lt_pow_left₀ hP.2.2.1 (le_of_lt hq0) (by omega))
  have hpkq_le1 : P.p ^ k - P.q ^ k ≤ 1 := by
    have hpk1 : P.p ^ k ≤ 1 := pow_le_one₀ (le_of_lt hP.p_pos) (le_of_lt hp1)
    have hqk0 : 0 ≤ P.q ^ k := pow_nonneg (le_of_lt hq0) k
    linarith
  have hlt_k : (P.p + lam) / (lam * (P.p - P.q)) < (k : ℝ) := by
    have h1 : Nat.floor ((P.p + lam) / (lam * (P.p - P.q))) < k :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hkK)
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Nat.succ_le_of_lt h1))
  have hratio : (P.p + lam) / (P.p - P.q) < lam * (k : ℝ) := by
    have hmul := (div_lt_iff₀ (mul_pos hlam hpq_pos)).mp hlt_k
    exact (div_lt_iff₀ hpq_pos).mpr (by linarith)
  have hstep : lam * (k : ℝ) < (P.p ^ k + lam * (k : ℝ)) / (P.p ^ k - P.q ^ k) := by
    rw [lt_div_iff₀ hpkq_pos]
    have hpk_pos : 0 < P.p ^ k := pow_pos hP.p_pos k
    have hlk_nn : 0 ≤ lam * (k : ℝ) := mul_nonneg (le_of_lt hlam) (Nat.cast_nonneg k)
    nlinarith
  have hcomb : (P.p + lam) / (P.p - P.q) < (P.p ^ k + lam * (k : ℝ)) / (P.p ^ k - P.q ^ k) :=
    lt_trans hratio hstep
  have hfin := mul_lt_mul_of_pos_left hcomb hmc_pos
  have hL : (m : ℝ) * P.c * ((P.p + lam) / (P.p - P.q)) =
      (m : ℝ) * P.c * (P.p + lam) / (P.p - P.q) := by ring
  have hR : (m : ℝ) * P.c * ((P.p ^ k + lam * (k : ℝ)) / (P.p ^ k - P.q ^ k)) =
      (m : ℝ) * P.c * (P.p ^ k + lam * (k : ℝ)) / (P.p ^ k - P.q ^ k) := by ring
  linarith

/-! ### 4. Low-Reliability `(1/2, 1/4)` Reversal Witnesses (`Thm 2c` + `NonVacuitySpec (NV2)`) -/

/-- Canonical low-reliability instance `(c, p, q) = (1, 1/2, 1/4)`. -/
noncomputable def lowRelParams : IdenticalParams where
  c := 1
  p := 1 / 2
  q := 1 / 4

lemma lowRelParams_valid : lowRelParams.Valid ∧ IsLowRelParams lowRelParams := by
  refine ⟨⟨by norm_num [lowRelParams], by norm_num [lowRelParams],
           by norm_num [lowRelParams], by norm_num [lowRelParams]⟩,
          ⟨rfl, rfl, rfl⟩⟩

private lemma fin3_ge_two_sets :
    ((Finset.univ : Finset (Fin 3)).powerset.filter (fun Y => 2 ≤ Y.card)) =
      { ({0, 1} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3)),
        ({1, 2} : Finset (Fin 3)), (Finset.univ : Finset (Fin 3)) } := by
  ext Y
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : (0 : Fin 3) ∈ Y <;> by_cases h1 : (1 : Fin 3) ∈ Y <;>
    by_cases h2 : (2 : Fin 3) ∈ Y
  · have hY : Y = Finset.univ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY; simp
  · have hY : Y = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY; simp
  · have hY : Y = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY; simp
  · have hY : Y = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY
    have h1 : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h2' : ({0} : Finset (Fin 3)) ≠ {0, 2} := by decide
    have h3 : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have h4 : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
    simp [h1, h2', h3, h4]
  · have hY : Y = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY; simp
  · have hY : Y = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY
    have h1 : ({1} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h2' : ({1} : Finset (Fin 3)) ≠ {0, 2} := by decide
    have h3 : ({1} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have h4 : ({1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    simp [h1, h2', h3, h4]
  · have hY : Y = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY
    have h1 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h2' : ({2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    have h3 : ({2} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have h4 : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    simp [h1, h2', h3, h4]
  · have hY : Y = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hY
    have h1 : (∅ : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h2' : (∅ : Finset (Fin 3)) ≠ {0, 2} := by decide
    have h3 : (∅ : Finset (Fin 3)) ≠ {1, 2} := by decide
    have h4 : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
    simp [h1, h2', h3, h4]

private lemma fin3_shirkCost_expand (I : MultitaskInstance 3) (S : Finset (Fin 3)) :
    I.shirkCost S =
      (if (0 : Fin 3) ∈ S then 0 else I.c 0) +
      (if (1 : Fin 3) ∈ S then 0 else I.c 1) +
      (if (2 : Fin 3) ∈ S then 0 else I.c 2) := by
  unfold MultitaskInstance.shirkCost
  have hfil : Finset.univ \ S = Finset.univ.filter (fun i : Fin 3 => i ∉ S) := by ext x; simp
  rw [hfil, Finset.sum_filter, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]

/-- Non-adaptive 2-of-3 reversal witness at `(p, q) = (1/2, 1/4)`, `m = 3, B = 12, v = 4/3`:
    total cost `= 80/11 < 22/3 = k1Cost`. -/
theorem lowRel_nonAdapt_witness {P : IdenticalParams} (hPl : IsLowRelParams P) :
    ∃ C : NonAdaptiveContract 3,
      C.Valid Finset.univ ∧ C.BoundedBy Finset.univ 12 ∧
      C.ImplementsFullEffort (P.toMultitask 3) ∧
      totalNonAdaptCost (P.toMultitask 3) (fun _ => 4 / 3) C ≤ 80 / 11 := by
  classical
  rcases hPl with ⟨hc, hp, hq⟩
  let C : NonAdaptiveContract 3 :=
    { μ := fun A => if A = Finset.univ then 8 / 11 else if A = ∅ then 3 / 11 else 0
      t := fun A Y => if A = Finset.univ ∧ 2 ≤ Y.card then 12 else 0 }
  have hne_ue : (Finset.univ : Finset (Fin 3)) ≠ ∅ := by decide
  have hCval : C.Valid Finset.univ := by
    refine ⟨?_, fun _ h => absurd (Finset.mem_univ _) h, ?_, ?_⟩
    · intro A; simp only [C]; split_ifs <;> norm_num
    · have hrew : ∀ A : Finset (Fin 3),
          C.μ A = (if A = Finset.univ then (8 / 11 : ℝ) else 0) +
                  (if A = ∅ then (3 / 11 : ℝ) else 0) := by
        intro A; simp only [C]
        by_cases hU : A = Finset.univ
        · subst hU; simp [hne_ue]
        · simp [hU]
      rw [Finset.sum_congr rfl fun A _ => hrew A, Finset.sum_add_distrib]
      have h1 : ∑ A : Finset (Fin 3), (if A = Finset.univ then (8 / 11 : ℝ) else 0) = 8 / 11 := by
        rw [Finset.sum_eq_single Finset.univ] <;> simp
      have h2 : ∑ A : Finset (Fin 3), (if A = ∅ then (3 / 11 : ℝ) else 0) = 3 / 11 := by
        rw [Finset.sum_eq_single ∅] <;> simp
      rw [h1, h2]; norm_num
    · intro _ _ _ _; simp only [C]; split_ifs <;> norm_num
  have hC_pay : ∀ S : Finset (Fin 3),
      C.expectedPay (P.toMultitask 3) S =
        (96 / 11 : ℝ) *
          (let x0 := (P.toMultitask 3).succProb S 0
           let x1 := (P.toMultitask 3).succProb S 1
           let x2 := (P.toMultitask 3).succProb S 2
           x0 * x1 * (1 - x2) + x0 * (1 - x1) * x2 + (1 - x0) * x1 * x2 + x0 * x1 * x2) := by
    intro S
    unfold NonAdaptiveContract.expectedPay
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
    · simp only [C, ↓reduceIte, true_and]
      have hinner :
          ∑ Y ∈ (Finset.univ : Finset (Fin 3)).powerset,
            (P.toMultitask 3).obsProb S Finset.univ Y * (if 2 ≤ Y.card then (12 : ℝ) else 0) =
          12 * ∑ Y ∈ (Finset.univ : Finset (Fin 3)).powerset.filter (fun Y => 2 ≤ Y.card),
            (P.toMultitask 3).obsProb S Finset.univ Y := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun Y _ => by split_ifs <;> ring
      rw [hinner, fin3_ge_two_sets]
      have hd1 : ({0, 1} : Finset (Fin 3)) ∉ ({ {0, 2}, {1, 2}, Finset.univ } : Finset (Finset (Fin 3))) := by decide
      have hd2 : ({0, 2} : Finset (Fin 3)) ∉ ({ {1, 2}, Finset.univ } : Finset (Finset (Fin 3))) := by decide
      have hd3 : ({1, 2} : Finset (Fin 3)) ∉ ({ Finset.univ } : Finset (Finset (Fin 3))) := by decide
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
      have hobs : ∀ Y : Finset (Fin 3),
          (P.toMultitask 3).obsProb S Finset.univ Y =
          (if (0 : Fin 3) ∈ Y then (P.toMultitask 3).succProb S 0 else 1 - (P.toMultitask 3).succProb S 0) *
          (if (1 : Fin 3) ∈ Y then (P.toMultitask 3).succProb S 1 else 1 - (P.toMultitask 3).succProb S 1) *
          (if (2 : Fin 3) ∈ Y then (P.toMultitask 3).succProb S 2 else 1 - (P.toMultitask 3).succProb S 2) := by
        intro Y
        unfold MultitaskInstance.obsProb
        rw [Fin.prod_univ_three]
      rw [hobs {0, 1}, hobs {0, 2}, hobs {1, 2}, hobs Finset.univ]
      have m01_0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
      have m01_1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
      have m01_2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
      have m02_0 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
      have m02_1 : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) := by decide
      have m02_2 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
      have m12_0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
      have m12_1 : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
      have m12_2 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
      simp only [m01_0, m01_1, m01_2, m02_0, m02_1, m02_2, m12_0, m12_1, m12_2,
        Finset.mem_univ, ↓reduceIte]
      ring
    · intro A _ hne
      simp only [C, hne, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨C, hCval, ?_, ?_, ?_⟩
  · intro _ _ _ _; simp only [C]; split_ifs <;> norm_num
  · intro S
    rw [fin3_shirkCost_expand, hC_pay Finset.univ, hC_pay S]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp only [h0, h1, h2, ↓reduceIte, IdenticalParams.toMultitask, MultitaskInstance.succProb,
        Finset.mem_univ, hc, hp, hq] <;>
      norm_num
  · unfold totalNonAdaptCost
    rw [hC_pay Finset.univ]
    have haudit : C.expectedAuditCost (fun _ => (4 / 3 : ℝ)) = 32 / 11 := by
      unfold NonAdaptiveContract.expectedAuditCost
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
      · simp [C, Finset.card_univ, Fintype.card_fin]; norm_num
      · intro A _ hne
        by_cases h0 : A = ∅
        · subst h0; simp
        · simp [C, hne, h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [haudit]
    simp only [IdenticalParams.toMultitask, MultitaskInstance.succProb, Finset.mem_univ,
      ↓reduceIte, hp]
    norm_num

/-- Depth-3 adaptive branch: query `i`; on `0` pay `0`; on `1` query `j`; on `1` pay `12`;
    on `0` query `k` and pay `12` iff `Y_k = 1`. -/
def lowRelBranch (i j k : Fin 3) : AuditTree 3 :=
  AuditTree.query i
    (AuditTree.query j (AuditTree.leaf 12)
      (AuditTree.query k (AuditTree.leaf 12) (AuditTree.leaf 0)))
    (AuditTree.leaf 0)

/-- Symmetrized empty-mixed depth-3 adaptive reversal tree `T*` for `(p, q) = (1/2, 1/4)`, `B = 12`. -/
noncomputable def lowRelTree : AuditTree 3 :=
  AuditTree.chance 4
    (fun r => match r.val with | 0 => 1 / 17 | _ => 16 / 51)
    (fun r => match r.val with
      | 0 => AuditTree.leaf 0
      | 1 => lowRelBranch 0 1 2
      | 2 => lowRelBranch 1 2 0
      | _ => lowRelBranch 2 0 1)

/-- Depth-3 adaptive tree reversal witness at `(p, q) = (1/2, 1/4)`, `m = 3, B = 12, v = 12/5`:
    total cost `= 696/85 < 42/5 = k1Cost`. -/
theorem lowRel_adaptive_witness {P : IdenticalParams} (hPl : IsLowRelParams P) :
    ∃ T : AuditTree 3,
      T.Valid Finset.univ ∧ T.BoundedPay 12 ∧ TreeImplementsFullEffort (P.toMultitask 3) T ∧
      totalTreeCost (P.toMultitask 3) (fun _ => 12 / 5) T ≤ 696 / 85 := by
  rcases hPl with ⟨hc, hp, hq⟩
  have hbr_val : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      (lowRelBranch i j k).Valid Finset.univ := by
    intro i j k hij hik hjk
    simp only [lowRelBranch, AuditTree.Valid, AuditTree.query, AuditTree.leaf, AuditTree.ValidAt,
      Bool.cond_true, Bool.cond_false, Finset.notMem_empty, Finset.mem_univ, Finset.mem_insert,
      not_or, not_false_eq_true, true_and, and_true]
    exact ⟨hij.symm, ⟨hjk.symm, hik.symm⟩⟩
  have hbr_bd : ∀ i j k : Fin 3, (lowRelBranch i j k).BoundedPay 12 := fun i j k => by
    simp only [lowRelBranch, AuditTree.query, AuditTree.leaf, AuditTree.BoundedPay,
      Bool.cond_true, Bool.cond_false]
    norm_num
  have hbr_pay : ∀ (S : Finset (Fin 3)) (i j k : Fin 3),
      (lowRelBranch i j k).expectedPay (P.toMultitask 3) S =
        12 * (P.toMultitask 3).succProb S i *
          ((P.toMultitask 3).succProb S j +
            (1 - (P.toMultitask 3).succProb S j) * (P.toMultitask 3).succProb S k) := by
    intro S i j k
    simp only [lowRelBranch, AuditTree.query, AuditTree.leaf, AuditTree.expectedPay,
      Bool.cond_true, Bool.cond_false]
    ring
  have hT_pay : ∀ S : Finset (Fin 3),
      lowRelTree.expectedPay (P.toMultitask 3) S =
        (64 / 17 : ℝ) *
          (let x0 := (P.toMultitask 3).succProb S 0
           let x1 := (P.toMultitask 3).succProb S 1
           let x2 := (P.toMultitask 3).succProb S 2
           x0 * (x1 + (1 - x1) * x2) + x1 * (x2 + (1 - x2) * x0) + x2 * (x0 + (1 - x0) * x1)) := by
    intro S
    simp only [lowRelTree, AuditTree.chance, AuditTree.expectedPay, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, AuditTree.leaf,
      AuditTree.expectedPay, mul_zero, zero_add]
    rw [hbr_pay S 0 1 2, hbr_pay S 1 2 0, hbr_pay S 2 0 1]
    ring
  refine ⟨lowRelTree, ?_, ?_, ?_, ?_⟩
  · simp only [lowRelTree, AuditTree.Valid, AuditTree.chance, AuditTree.ValidAt]
    refine ⟨?_, ?_, ?_⟩
    · intro r; fin_cases r <;> norm_num
    · rw [Fin.sum_univ_four]; norm_num
    · intro (r : Fin 4)
      fin_cases r
      · exact trivial
      · exact hbr_val 0 1 2 (by decide) (by decide) (by decide)
      · exact hbr_val 1 2 0 (by decide) (by decide) (by decide)
      · exact hbr_val 2 0 1 (by decide) (by decide) (by decide)
  · simp only [lowRelTree, AuditTree.chance, AuditTree.BoundedPay]
    intro (r : Fin 4)
    fin_cases r
    · exact ⟨le_refl 0, by norm_num⟩
    · exact hbr_bd 0 1 2
    · exact hbr_bd 1 2 0
    · exact hbr_bd 2 0 1
  · intro S
    rw [fin3_shirkCost_expand, hT_pay Finset.univ, hT_pay S]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp only [h0, h1, h2, ↓reduceIte, IdenticalParams.toMultitask, MultitaskInstance.succProb,
        Finset.mem_univ, hc, hp, hq] <;>
      norm_num
  · unfold totalTreeCost
    rw [hT_pay Finset.univ]
    have hbr_cost : ∀ i j k : Fin 3,
        (lowRelBranch i j k).expectedAuditCost (P.toMultitask 3) (fun _ => (12 / 5 : ℝ)) Finset.univ =
          21 / 5 := by
      intro i j k
      simp only [lowRelBranch, AuditTree.query, AuditTree.leaf, AuditTree.expectedAuditCost,
        Bool.cond_true, Bool.cond_false, IdenticalParams.toMultitask, MultitaskInstance.succProb,
        Finset.mem_univ, ↓reduceIte, hp]
      norm_num
    have hT_cost :
        lowRelTree.expectedAuditCost (P.toMultitask 3) (fun _ => (12 / 5 : ℝ)) Finset.univ =
          336 / 85 := by
      simp only [lowRelTree, AuditTree.chance, AuditTree.expectedAuditCost, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, AuditTree.leaf,
        AuditTree.expectedAuditCost, mul_zero, zero_add]
      rw [hbr_cost 0 1 2, hbr_cost 1 2 0, hbr_cost 2 0 1]
      norm_num
    rw [hT_cost]
    simp only [IdenticalParams.toMultitask, MultitaskInstance.succProb, Finset.mem_univ,
      ↓reduceIte, hp]
    norm_num

/-- **Combined Main Theorem (2c):** Exact 3-regime anti-bundling phase diagram (`p + q ≥ 1`),
    unconditional adaptive threshold, bounded AoN batch size `K0`, and low-reliability reversal. -/
theorem mainTheorem2c :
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
          totalTreeCost (P.toMultitask 3) (fun _ => 12 / 5) T < 42 / 5)) := by
  refine ⟨?_, fun P lam hP hq0 hp1 hlam => aon_bounded_batch_size hP hq0 hp1 hlam, ?_⟩
  · intro m P v B hP hm2 hq0 hp1 hv hB_lb
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_pos : 0 < B :=
      lt_of_lt_of_le (div_pos (mul_pos hm_pos hP.1) (sub_pos.mpr hP.2.2.1)) hB_lb
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hpq1 hlam T hTv hTb hTic
      exact adaptive_k1_optimal_of_bellman hP hp1 hv hB_pos (Or.inl ⟨hpq1, hlam⟩) T hTv hTb hTic
    · intro hpq1 hlam_lo hlam_hi
      refine ⟨fun C hCv hCb hCic =>
          regime2_nonAdapt_lower hP hq0 hp1 hv hB_pos hpq1 hlam_lo C hCv hCb hCic,
        regime2_adaptive_strict_witness hP hm2 hq0 hp1 hv hB_lb hpq1 hlam_hi⟩
    · intro hpq1 hlam_hi
      exact regime3_nonAdapt_strict_witness hP hm2 hq0 hp1 hv hB_lb hpq1 hlam_hi
    · intro hlam T hTv hTb hTic
      exact adaptive_k1_optimal_of_bellman hP hp1 hv hB_pos (Or.inr hlam) T hTv hTb hTic
  · refine ⟨⟨lowRelParams, lowRelParams_valid⟩, fun P _ hPl => ?_⟩
    rcases lowRel_nonAdapt_witness hPl with ⟨C, hCv, hCb, hCic, hCcost⟩
    rcases lowRel_adaptive_witness hPl with ⟨T, hTv, hTb, hTic, hTcost⟩
    exact ⟨⟨C, hCv, hCb, hCic, lt_of_le_of_lt hCcost (by norm_num)⟩,
           ⟨T, hTv, hTb, hTic, lt_of_le_of_lt hTcost (by norm_num)⟩⟩

/-- Concrete rational witness **`NonVacuitySpec (NV2)`** at `(p, q) = (1/2, 1/4)`, `B = 12`. -/
theorem nonVacuity_NV2 :
    ∃ P : IdenticalParams, P.Valid ∧ IsLowRelParams P ∧
      (∃ C : NonAdaptiveContract 3,
        C.Valid Finset.univ ∧ C.BoundedBy Finset.univ 12 ∧
        C.ImplementsFullEffort (P.toMultitask 3) ∧
        totalNonAdaptCost (P.toMultitask 3) (fun _ => 4 / 3) C ≤ 80 / 11) ∧
      (∃ T : AuditTree 3,
        T.Valid Finset.univ ∧ T.BoundedPay 12 ∧ TreeImplementsFullEffort (P.toMultitask 3) T ∧
        totalTreeCost (P.toMultitask 3) (fun _ => 12 / 5) T ≤ 696 / 85) :=
  ⟨lowRelParams, lowRelParams_valid.1, lowRelParams_valid.2,
   lowRel_nonAdapt_witness lowRelParams_valid.2,
   lowRel_adaptive_witness lowRelParams_valid.2⟩

end AuditedMultitask

end
