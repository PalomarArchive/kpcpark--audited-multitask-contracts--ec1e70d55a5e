module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core
public import AuditedMultitask.TP2

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 7b: Exact Second-Difference Identity & 2-Constraint Reduction (Thm 3b)

Proves `MainTheorem3Spec (3b)`:
- Exact first-difference identity for `hyperBinomTail`:
  `F^{(m, k)}_s(l + 1) - F^{(m, k)}_s(l) = (k / m) (p - q) P^{(m - 1, k - 1)}_l(s - 1)`.
- Guarded exact second-difference identities (`k = 1` linear `Δ² = 0`; `2 ≤ k ≤ m` exact
  `k(k-1)/(m(m-1)) (p-q)² (P(s-2) - P(s-1))`).
- Division-free 3-term `TP_2` variation-diminishing property (`A₁ B₂ ≥ B₁ A₂`) showing every
  randomized threshold contract `(s, α)` has convex-then-concave expected payment in `l`.
- Discrete unimodal endpoint lemma and exact 2-constraint IC reduction for all `1 ≤ k ≤ m`.
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Exact First- & Second-Difference Identities (`MainTheorem3Spec (3b-i)`) -/

/-- Convolution with a single Bernoulli distribution at `u ≥ 1`. -/
lemma seqConv_bern_succ (f : ℕ → ℝ) (r : ℝ) (u : ℕ) :
    seqConv f (bernPMF r) (u + 1) = (1 - r) * f (u + 1) + r * f u := by
  unfold seqConv
  have hterm : ∀ x ∈ Finset.range (u + 2),
      f x * bernPMF r (u + 1 - x) =
        (if x = u + 1 then (1 - r) * f (u + 1) else 0) +
        (if x = u then r * f u else 0) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    unfold bernPMF
    by_cases h1 : x = u + 1
    · subst h1; simp [mul_comm]
    · by_cases h2 : x = u
      · subst h2; simp [mul_comm]
      · have ha : u + 1 - x ≠ 0 := by omega
        have hb : u + 1 - x ≠ 1 := by omega
        simp [h1, h2, ha, hb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hu1 : u + 1 ∈ Finset.range (u + 2) := Finset.mem_range.mpr (by omega)
  have hu0 : u ∈ Finset.range (u + 2) := Finset.mem_range.mpr (by omega)
  simp only [Finset.sum_ite_eq', hu1, hu0, ↓reduceIte]

/-- Telescoping sum of `(f(u - 1) - f(u))` over `Icc (a + 1) b`. -/
lemma sum_Icc_pred_sub (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ u ∈ Finset.Icc (a + 1) b, (f (u - 1) - f u) = f a - f b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := Nat.le_zero.mp hab
      subst ha0
      simp
  | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hemp : Finset.Icc (b + 2) (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, sub_self]
      · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : b + 1 ∉ Finset.Icc (a + 1) b := by simp
        rw [hIcc, Finset.sum_insert hnot, ih hle]
        have hsub : b + 1 - 1 = b := by omega
        rw [hsub]; ring

/-- Upper tail of `Bin(j, p) * Bin(r, q)`. -/
def convTail (j r : ℕ) (p q : ℝ) (s : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc s (j + r), binomConvPMF j r p q u

/-- Swapping one `q`-Bernoulli for one `p`-Bernoulli increases `convTail` by `(p - q) * PMF(s - 1)`. -/
lemma convTail_step (j r s' : ℕ) (p q : ℝ) (hs : s' ≤ j + r) :
    convTail (j + 1) r p q (s' + 1) - convTail j (r + 1) p q (s' + 1) =
      (p - q) * binomConvPMF j r p q s' := by
  unfold convTail
  have h1 : j + 1 + r = j + r + 1 := by omega
  have h2 : j + (r + 1) = j + r + 1 := by omega
  rw [h1, h2, ← Finset.sum_sub_distrib]
  set f : ℕ → ℝ := binomConvPMF j r p q
  have hterm : ∀ u ∈ Finset.Icc (s' + 1) (j + r + 1),
      binomConvPMF (j + 1) r p q u - binomConvPMF j (r + 1) p q u =
        (p - q) * (f (u - 1) - f u) := by
    intro u hu
    have hu1 : 1 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
    obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu1
    have hP : binomConvPMF (j + 1) r p q (u' + 1) = seqConv f (bernPMF p) (u' + 1) := by
      change seqConv (binomPMF (j + 1) p) (binomPMF r q) (u' + 1) = _
      have hsucc : binomPMF (j + 1) p = seqConv (binomPMF j p) (bernPMF p) :=
        funext (binomPMF_succ_eq_conv_bern j p)
      rw [hsucc, seqConv_assoc]
      have hswap : seqConv (bernPMF p) (binomPMF r q) = seqConv (binomPMF r q) (bernPMF p) :=
        funext (seqConv_comm _ _)
      rw [hswap, ← seqConv_assoc]
      rfl
    have hQ : binomConvPMF j (r + 1) p q (u' + 1) = seqConv f (bernPMF q) (u' + 1) := by
      change seqConv (binomPMF j p) (binomPMF (r + 1) q) (u' + 1) = _
      have hsucc : binomPMF (r + 1) q = seqConv (binomPMF r q) (bernPMF q) :=
        funext (binomPMF_succ_eq_conv_bern r q)
      rw [hsucc, ← seqConv_assoc]
      rfl
    rw [hP, hQ, seqConv_bern_succ, seqConv_bern_succ]
    have hsub : u' + 1 - 1 = u' := by omega
    rw [hsub]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_Icc_pred_sub f s' (j + r + 1) (by omega)]
  have hzero : f (j + r + 1) = 0 := binomConvPMF_eq_zero_gt j r p q (by omega)
  rw [hzero, sub_zero]

/-- Rewriting `hyperBinomTail` via `convTail`. -/
lemma hyperBinomTail_eq_sum_convTail (m k ell s : ℕ) (p q : ℝ) :
    hyperBinomTail m k ell p q s =
      (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
          convTail j (k - j) p q s) / (Nat.choose m k : ℝ) := by
  unfold hyperBinomTail hyperBinomPMF
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum]
  congr 1
  unfold convTail
  have hadd : j + (k - j) = k := by omega
  rw [hadd]

/-- Exact first-difference identity for `hyperBinomTail` (`1 ≤ k ≤ m`, `l + 1 ≤ m`, `1 ≤ s ≤ k`). -/
theorem hyperBinomTail_first_diff {m k l s : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hl : l + 1 ≤ m) (hs1 : 1 ≤ s) (hsk : s ≤ k) (p q : ℝ) :
    hyperBinomTail m k (l + 1) p q s - hyperBinomTail m k l p q s =
      (k : ℝ) / (m : ℝ) * (p - q) * hyperBinomPMF (m - 1) (k - 1) l p q (s - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hk1 hkm)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs1
  have hk'm' : k' ≤ m' := by omega
  have hlm' : l ≤ m' := by omega
  have hs'k' : s' ≤ k' := by omega
  rw [hyperBinomTail_eq_sum_convTail, hyperBinomTail_eq_sum_convTail]
  set T : ℕ → ℝ := fun j => convTail j (k' + 1 - j) p q (s' + 1)
  have hnum1 :
      ∑ j ∈ Finset.range (k' + 2),
        ((Nat.choose (l + 1) j * Nat.choose (m' + 1 - (l + 1)) (k' + 1 - j) : ℕ) : ℝ) * T j =
      (∑ j ∈ Finset.range (k' + 2),
        ((Nat.choose l j * Nat.choose (m' - l) (k' + 1 - j) : ℕ) : ℝ) * T j) +
      (∑ j ∈ Finset.range (k' + 1),
        ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) * T (j + 1)) := by
    have hsubm : m' + 1 - (l + 1) = m' - l := by omega
    rw [hsubm]
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs =>
      arg 1
      rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
    rw [add_right_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsubk : k' + 1 - (j + 1) = k' - j := by omega
    rw [hsubk, Nat.choose_succ_succ l j]
    push_cast; ring
  have hnum0 :
      ∑ j ∈ Finset.range (k' + 2),
        ((Nat.choose l j * Nat.choose (m' + 1 - l) (k' + 1 - j) : ℕ) : ℝ) * T j =
      (∑ j ∈ Finset.range (k' + 2),
        ((Nat.choose l j * Nat.choose (m' - l) (k' + 1 - j) : ℕ) : ℝ) * T j) +
      (∑ j ∈ Finset.range (k' + 1),
        ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) * T j) := by
    have hsubm : m' + 1 - l = (m' - l) + 1 := by omega
    rw [hsubm]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs =>
      arg 1
      rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
    rw [add_right_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk' : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsubk : k' + 1 - j = (k' - j) + 1 := by omega
    rw [hsubk, Nat.choose_succ_succ (m' - l) (k' - j)]
    push_cast; ring
  have hdiff_num :
      (∑ j ∈ Finset.range (k' + 2),
        ((Nat.choose (l + 1) j * Nat.choose (m' + 1 - (l + 1)) (k' + 1 - j) : ℕ) : ℝ) * T j) -
      (∑ j ∈ Finset.range (k' + 2),
        ((Nat.choose l j * Nat.choose (m' + 1 - l) (k' + 1 - j) : ℕ) : ℝ) * T j) =
      (p - q) * ∑ j ∈ Finset.range (k' + 1),
        ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) *
          binomConvPMF j (k' - j) p q s' := by
    rw [hnum1, hnum0]
    have hcancel :
        (∑ j ∈ Finset.range (k' + 1),
          ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) * T (j + 1)) -
        (∑ j ∈ Finset.range (k' + 1),
          ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) * T j) =
        ∑ j ∈ Finset.range (k' + 1),
          ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) * (T (j + 1) - T j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hstep :
        ∑ j ∈ Finset.range (k' + 1),
          ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) * (T (j + 1) - T j) =
        (p - q) * ∑ j ∈ Finset.range (k' + 1),
          ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) *
            binomConvPMF j (k' - j) p q s' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk' : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : k' + 1 - (j + 1) = k' - j := by omega
      have hsub0 : k' + 1 - j = (k' - j) + 1 := by omega
      have hT : T (j + 1) - T j = (p - q) * binomConvPMF j (k' - j) p q s' := by
        simp only [T, hsub1, hsub0]
        exact convTail_step j (k' - j) s' p q (by omega)
      rw [hT]; ring
    linarith
  have hsub1 : m' + 1 - 1 = m' := by omega
  have hsub2 : k' + 1 - 1 = k' := by omega
  have hsub3 : s' + 1 - 1 = s' := by omega
  rw [hsub1, hsub2, hsub3]
  unfold hyperBinomPMF
  have habs_nat : (m' + 1) * Nat.choose m' k' = Nat.choose (m' + 1) (k' + 1) * (k' + 1) := by
    have hfac : 0 < k'.factorial * (m' - k').factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hfac ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial hk'm'
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k' + 1 ≤ m' + 1 by omega)
    have hsub_mk : m' + 1 - (k' + 1) = m' - k' := by omega
    rw [hsub_mk, Nat.factorial_succ k', Nat.factorial_succ m'] at h2
    calc
      (m' + 1) * Nat.choose m' k' * (k'.factorial * (m' - k').factorial)
          = (m' + 1) * (Nat.choose m' k' * k'.factorial * (m' - k').factorial) := by ring
      _ = (m' + 1) * m'.factorial := by rw [h1]
      _ = Nat.choose (m' + 1) (k' + 1) * ((k' + 1) * k'.factorial) * (m' - k').factorial := h2.symm
      _ = Nat.choose (m' + 1) (k' + 1) * (k' + 1) * (k'.factorial * (m' - k').factorial) := by ring
  have habs : ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' k' : ℝ) =
      (Nat.choose (m' + 1) (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by
    exact_mod_cast habs_nat
  have hcm1_ne : (Nat.choose (m' + 1) (k' + 1) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hcm0_ne : (Nat.choose m' k' : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hk'm'))
  have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← sub_div, hdiff_num]
  set S_sum := ∑ j ∈ Finset.range (k' + 1),
    ((Nat.choose l j * Nat.choose (m' - l) (k' - j) : ℕ) : ℝ) *
      binomConvPMF j (k' - j) p q s'
  field_simp [hcm1_ne, hcm0_ne, hm_ne]
  calc
    (p - q) * S_sum * ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' k' : ℝ)
        = (p - q) * S_sum * (((m' + 1 : ℕ) : ℝ) * (Nat.choose m' k' : ℝ)) := by ring
    _ = (p - q) * S_sum * ((Nat.choose (m' + 1) (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ)) := by rw [habs]
    _ = (p - q) * S_sum * (Nat.choose (m' + 1) (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by ring

/-- **Main Theorem 3 (3b-i, `k = 1`):** Linear vanishing of `Δ²_l F^{(m, 1)}_1(l) = 0`. -/
theorem hyperBinomTail_second_diff_k1 {m l : ℕ} (hm : 1 ≤ m) (hl : l + 2 ≤ m)
    (p q : ℝ) :
    hyperBinomTail m 1 (l + 2) p q 1 - 2 * hyperBinomTail m 1 (l + 1) p q 1 +
      hyperBinomTail m 1 l p q 1 = 0 := by
  have hd1 := hyperBinomTail_first_diff (m := m) (k := 1) (l := l + 1) (s := 1)
    (le_refl 1) hm hl (le_refl 1) (le_refl 1) p q
  have hd0 := hyperBinomTail_first_diff (m := m) (k := 1) (l := l) (s := 1)
    (le_refl 1) hm (by omega) (le_refl 1) (le_refl 1) p q
  have hpmf0 : ∀ ell : ℕ, hyperBinomPMF (m - 1) 0 ell p q 0 = 1 := by
    intro ell
    unfold hyperBinomPMF binomConvPMF binomPMF
    simp
  rw [show 1 - 1 = 0 by omega, hpmf0 (l + 1)] at hd1
  rw [show 1 - 1 = 0 by omega, hpmf0 l] at hd0
  linarith

/-- **Main Theorem 3 (3b-i, `2 ≤ k ≤ m`):** Guarded exact second-difference identity. -/
theorem hyperBinomTail_second_diff {m k l s : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    (hl : l + 2 ≤ m) (hs1 : 1 ≤ s) (hsk : s ≤ k) (p q : ℝ) :
    hyperBinomTail m k (l + 2) p q s - 2 * hyperBinomTail m k (l + 1) p q s +
      hyperBinomTail m k l p q s =
      ((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) * (p - q) ^ 2 *
        ((if 2 ≤ s then hyperBinomPMF (m - 2) (k - 2) l p q (s - 2) else 0) -
         (if s ≤ k - 1 then hyperBinomPMF (m - 2) (k - 2) l p q (s - 1) else 0)) := by
  have hd1 := hyperBinomTail_first_diff (m := m) (k := k) (l := l + 1) (s := s)
    (by omega) hkm hl hs1 hsk p q
  have hd0 := hyperBinomTail_first_diff (m := m) (k := k) (l := l) (s := s)
    (by omega) hkm (by omega) hs1 hsk p q
  have hstep1 :
      hyperBinomTail m k (l + 2) p q s - 2 * hyperBinomTail m k (l + 1) p q s +
        hyperBinomTail m k l p q s =
      (k : ℝ) / (m : ℝ) * (p - q) *
        (hyperBinomPMF (m - 1) (k - 1) (l + 1) p q (s - 1) -
          hyperBinomPMF (m - 1) (k - 1) l p q (s - 1)) := by
    linarith
  have hpmf_tail : ∀ ell : ℕ,
      hyperBinomPMF (m - 1) (k - 1) ell p q (s - 1) =
        hyperBinomTail (m - 1) (k - 1) ell p q (s - 1) -
          hyperBinomTail (m - 1) (k - 1) ell p q s := by
    intro ell
    unfold hyperBinomTail
    have hIcc : Finset.Icc (s - 1) (k - 1) = insert (s - 1) (Finset.Icc s (k - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : s - 1 ∉ Finset.Icc s (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    ring
  have hdiffA :
      hyperBinomTail (m - 1) (k - 1) (l + 1) p q (s - 1) -
        hyperBinomTail (m - 1) (k - 1) l p q (s - 1) =
      ((k - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (p - q) *
        (if 2 ≤ s then hyperBinomPMF (m - 2) (k - 2) l p q (s - 2) else 0) := by
    by_cases hs2 : 2 ≤ s
    · simp only [hs2, ↓reduceIte]
      have h := hyperBinomTail_first_diff (m := m - 1) (k := k - 1) (l := l) (s := s - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) p q
      simpa [show m - 1 - 1 = m - 2 by omega, show k - 1 - 1 = k - 2 by omega,
             show s - 1 - 1 = s - 2 by omega] using h
    · simp only [hs2, ↓reduceIte, mul_zero]
      have hs_eq : s - 1 = 0 := by omega
      rw [hs_eq]
      have htail0 : ∀ ell ≤ m - 1, hyperBinomTail (m - 1) (k - 1) ell p q 0 = 1 := by
        intro ell hell
        unfold hyperBinomTail
        have hIcc : Finset.Icc 0 (k - 1) = Finset.range ((k - 1) + 1) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_range]; omega
        rw [hIcc]
        exact hyperBinomPMF_sum_one (by omega) hell p q
      rw [htail0 (l + 1) (by omega), htail0 l (by omega), sub_self]
  have hdiffB :
      hyperBinomTail (m - 1) (k - 1) (l + 1) p q s -
        hyperBinomTail (m - 1) (k - 1) l p q s =
      ((k - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (p - q) *
        (if s ≤ k - 1 then hyperBinomPMF (m - 2) (k - 2) l p q (s - 1) else 0) := by
    by_cases hsk1 : s ≤ k - 1
    · simp only [hsk1, ↓reduceIte]
      have h := hyperBinomTail_first_diff (m := m - 1) (k := k - 1) (l := l) (s := s)
        (by omega) (by omega) (by omega) hs1 hsk1 p q
      simpa [show m - 1 - 1 = m - 2 by omega, show k - 1 - 1 = k - 2 by omega] using h
    · simp only [hsk1, ↓reduceIte, mul_zero]
      have htail_hi : ∀ ell : ℕ, hyperBinomTail (m - 1) (k - 1) ell p q s = 0 := by
        intro ell
        unfold hyperBinomTail
        have hemp : Finset.Icc s (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
      rw [htail_hi (l + 1), htail_hi l, sub_self]
  rw [hstep1, hpmf_tail (l + 1), hpmf_tail l]
  have hsub :
      (hyperBinomTail (m - 1) (k - 1) (l + 1) p q (s - 1) -
        hyperBinomTail (m - 1) (k - 1) (l + 1) p q s) -
      (hyperBinomTail (m - 1) (k - 1) l p q (s - 1) -
        hyperBinomTail (m - 1) (k - 1) l p q s) =
      (hyperBinomTail (m - 1) (k - 1) (l + 1) p q (s - 1) -
        hyperBinomTail (m - 1) (k - 1) l p q (s - 1)) -
      (hyperBinomTail (m - 1) (k - 1) (l + 1) p q s -
        hyperBinomTail (m - 1) (k - 1) l p q s) := by ring
  rw [hsub, hdiffA, hdiffB]
  push_cast
  ring

/-! ### 2. Division-Free 3-Term `TP_2` VDP, Unimodal Endpoint Lemma & 2-Constraint Reduction -/

/-- Division-free `TP_2` sign-crossing lemma: `A₁ B₂ ≥ B₁ A₂` forbids a negative-to-positive
    sign reversal of `A - B`. -/
lemma tp2_sign_crossing {A₁ B₁ A₂ B₂ : ℝ}
    (hA1 : 0 ≤ A₁) (hB1 : 0 ≤ B₁) (hA2 : 0 ≤ A₂) (hB2 : 0 ≤ B₂)
    (htp : B₁ * A₂ ≤ A₁ * B₂) (hneg : A₁ - B₁ < 0) : A₂ - B₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hA2_pos : 0 < A₂ := by linarith
  have h1 : A₁ * B₂ ≤ A₁ * A₂ := mul_le_mul_of_nonneg_left (show B₂ ≤ A₂ by linarith) hA1
  have h2 : A₁ * A₂ < B₁ * A₂ := mul_lt_mul_of_pos_right (by linarith) hA2_pos
  have _ := hB1; have _ := hA2
  linarith

/-- Clean unguarded second-difference form for `1 ≤ r ≤ k` (using `Q(l, k - 1) = 0`). -/
lemma hyperBinomTail_second_diff_clean {m k l r : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    (hl : l + 2 ≤ m) (hr1 : 1 ≤ r) (hrk : r ≤ k) (p q : ℝ) :
    hyperBinomTail m k (l + 2) p q r - 2 * hyperBinomTail m k (l + 1) p q r +
      hyperBinomTail m k l p q r =
      ((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) * (p - q) ^ 2 *
        ((if 2 ≤ r then hyperBinomPMF (m - 2) (k - 2) l p q (r - 2) else 0) -
         hyperBinomPMF (m - 2) (k - 2) l p q (r - 1)) := by
  rw [hyperBinomTail_second_diff hk2 hkm hl hr1 hrk p q]
  congr 1
  congr 1
  by_cases hrk1 : r ≤ k - 1
  · simp [hrk1]
  · simp only [hrk1, ↓reduceIte]
    have hgt : k - 2 < r - 1 := by omega
    rw [hyperBinomPMF_eq_zero_gt (m - 2) (k - 2) l p q hgt]

/-- Every randomized `k`-audit threshold contract `(s, α)` has convex-then-concave expected payment
    in effort level `l ∈ {0, ..., m}` (no negative-to-positive sign change of `Δ²_l`). -/
theorem threshold_convex_then_concave {m k s : ℕ} {p q B α : ℝ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hsk : s ≤ k)
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    (hB0 : 0 ≤ B) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let g : ℕ → ℝ := fun l =>
      B * (α * hyperBinomTail m k l p q s + (1 - α) * hyperBinomTail m k l p q (s + 1))
    ∀ l₁ l₂ : ℕ, l₁ < l₂ → l₂ + 2 ≤ m →
      g (l₁ + 2) - 2 * g (l₁ + 1) + g l₁ < 0 →
      g (l₂ + 2) - 2 * g (l₂ + 1) + g l₂ ≤ 0 := by
  intro g l₁ l₂ hl12 hl2m hneg1
  have hp0 : 0 ≤ p := le_trans hq0 hqp
  have hq1 : q ≤ 1 := le_trans hqp hp1
  have htail0 : ∀ l ≤ m, hyperBinomTail m k l p q 0 = 1 := by
    intro l hl
    unfold hyperBinomTail
    have hIcc : Finset.Icc 0 k = Finset.range (k + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc]
    exact hyperBinomPMF_sum_one hkm hl p q
  have htail_hi : ∀ l : ℕ, hyperBinomTail m k l p q (k + 1) = 0 := by
    intro l
    unfold hyperBinomTail
    have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
  have hd2_g : ∀ l,
      g (l + 2) - 2 * g (l + 1) + g l =
      B * (α * (hyperBinomTail m k (l + 2) p q s - 2 * hyperBinomTail m k (l + 1) p q s +
                  hyperBinomTail m k l p q s) +
           (1 - α) * (hyperBinomTail m k (l + 2) p q (s + 1) -
                        2 * hyperBinomTail m k (l + 1) p q (s + 1) +
                        hyperBinomTail m k l p q (s + 1))) := by
    intro l; simp only [g]; ring
  -- Case k = 1: Δ² g ≡ 0
  by_cases hk_eq : k = 1
  · subst hk_eq
    have hzero : g (l₂ + 2) - 2 * g (l₂ + 1) + g l₂ = 0 := by
      rw [hd2_g l₂]
      have h1 := hyperBinomTail_second_diff_k1 hkm hl2m p q
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsk with rfl | rfl
      · rw [htail0 (l₂ + 2) hl2m, htail0 (l₂ + 1) (by omega), htail0 l₂ (by omega),
            Nat.zero_add, h1]
        ring
      · rw [htail_hi (l₂ + 2), htail_hi (l₂ + 1), htail_hi l₂, h1]
        ring
    linarith
  -- Case k ≥ 2
  have hk2 : 2 ≤ k := by omega
  set c0 : ℝ := B * (((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) * (p - q) ^ 2)
  have hc0_nn : 0 ≤ c0 := by positivity
  set Q : ℕ → ℕ → ℝ := fun l j => hyperBinomPMF (m - 2) (k - 2) l p q j
  have hQ_nn : ∀ l j, 0 ≤ Q l j := fun l j => hyperBinomPMF_nonneg (m - 2) (k - 2) l hp0 hp1 hq0 hq1 j
  have hQ_tp2 : ∀ j₁ j₂, j₁ ≤ j₂ → Q l₁ j₂ * Q l₂ j₁ ≤ Q l₁ j₁ * Q l₂ j₂ := fun j₁ j₂ hj =>
    hyperBinomPMF_tp2 (by omega) hq0 hqp hp1 (le_of_lt hl12) (by omega) hj
  by_cases hs0 : s = 0
  · subst hs0
    have hval : g (l₂ + 2) - 2 * g (l₂ + 1) + g l₂ = -c0 * (1 - α) * Q l₂ 0 := by
      rw [hd2_g l₂, htail0 (l₂ + 2) hl2m, htail0 (l₂ + 1) (by omega), htail0 l₂ (by omega)]
      have h1 := hyperBinomTail_second_diff_clean hk2 hkm hl2m (le_refl 1) (by omega) p q
      simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, Nat.sub_self, zero_sub] at h1
      rw [h1]; simp only [c0, Q]; ring
    rw [hval]
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hnn : 0 ≤ c0 * (1 - α) * Q l₂ 0 := mul_nonneg (mul_nonneg hc0_nn h1α) (hQ_nn l₂ 0)
    linarith
  by_cases hsk_eq : s = k
  · subst s
    have hval1 : g (l₁ + 2) - 2 * g (l₁ + 1) + g l₁ = c0 * α * Q l₁ (k - 2) := by
      rw [hd2_g l₁, htail_hi (l₁ + 2), htail_hi (l₁ + 1), htail_hi l₁]
      have h1 := hyperBinomTail_second_diff_clean (l := l₁) hk2 hkm (by omega) (by omega) (le_refl k) p q
      have hgt : k - 2 < k - 1 := by omega
      rw [hyperBinomPMF_eq_zero_gt (m - 2) (k - 2) l₁ p q hgt, sub_zero] at h1
      simp only [hk2, ↓reduceIte] at h1
      rw [h1]; simp only [c0, Q]; ring
    have hnn1 : 0 ≤ c0 * α * Q l₁ (k - 2) := mul_nonneg (mul_nonneg hc0_nn hα0) (hQ_nn l₁ (k - 2))
    linarith
  -- Now 1 ≤ s ≤ k - 1, so both s and s + 1 lie in [1, k]
  have hs1 : 1 ≤ s := by omega
  have hsk1 : s + 1 ≤ k := by omega
  by_cases hc0_zero : c0 = 0
  · have hval2 : g (l₂ + 2) - 2 * g (l₂ + 1) + g l₂ = 0 := by
      rw [hd2_g l₂,
          hyperBinomTail_second_diff_clean hk2 hkm hl2m hs1 hsk p q,
          hyperBinomTail_second_diff_clean hk2 hkm hl2m (by omega) hsk1 p q]
      have : B * (α * (((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) * (p - q) ^ 2 *
              ((if 2 ≤ s then Q l₂ (s - 2) else 0) - Q l₂ (s - 1))) +
            (1 - α) * (((k * (k - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) * (p - q) ^ 2 *
              ((if 2 ≤ s + 1 then Q l₂ (s + 1 - 2) else 0) - Q l₂ (s + 1 - 1)))) =
          c0 * (α * ((if 2 ≤ s then Q l₂ (s - 2) else 0) - Q l₂ (s - 1)) +
            (1 - α) * ((if 2 ≤ s + 1 then Q l₂ (s + 1 - 2) else 0) - Q l₂ (s + 1 - 1))) := by
        simp only [c0]; ring
      change B * _ = 0
      rw [this, hc0_zero, zero_mul]
    linarith
  have hc0_pos : 0 < c0 := lt_of_le_of_ne hc0_nn (Ne.symm hc0_zero)
  have hform : ∀ l, l + 2 ≤ m →
      g (l + 2) - 2 * g (l + 1) + g l =
      c0 * (α * (if 2 ≤ s then Q l (s - 2) else 0) + (1 - 2 * α) * Q l (s - 1) - (1 - α) * Q l s) := by
    intro l hlm
    rw [hd2_g l,
        hyperBinomTail_second_diff_clean hk2 hkm hlm hs1 hsk p q,
        hyperBinomTail_second_diff_clean hk2 hkm hlm (by omega) hsk1 p q]
    have hs2 : 2 ≤ s + 1 := by omega
    have hsub1 : s + 1 - 2 = s - 1 := by omega
    have hsub2 : s + 1 - 1 = s := by omega
    simp only [hs2, ↓reduceIte, hsub1, hsub2]
    simp only [c0, Q]; ring
  rw [hform l₁ (by omega)] at hneg1
  rw [hform l₂ hl2m]
  have hneg1' :
      α * (if 2 ≤ s then Q l₁ (s - 2) else 0) + (1 - 2 * α) * Q l₁ (s - 1) - (1 - α) * Q l₁ s < 0 :=
    neg_of_mul_neg_right hneg1 hc0_nn
  refine mul_nonpos_of_nonneg_of_nonpos hc0_nn ?_
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  by_cases hs_one : s = 1
  · subst hs_one
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, mul_zero, zero_add, Nat.sub_self] at hneg1' ⊢
    by_cases h12α : 1 - 2 * α ≤ 0
    · have h1 : (1 - 2 * α) * Q l₂ 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h12α (hQ_nn l₂ 0)
      have h2 : 0 ≤ (1 - α) * Q l₂ 1 := mul_nonneg h1α (hQ_nn l₂ 1)
      linarith
    · push Not at h12α
      have htp := hQ_tp2 0 1 (by omega)
      refine tp2_sign_crossing
        (mul_nonneg (le_of_lt h12α) (hQ_nn l₁ 0)) (mul_nonneg h1α (hQ_nn l₁ 1))
        (mul_nonneg (le_of_lt h12α) (hQ_nn l₂ 0)) (mul_nonneg h1α (hQ_nn l₂ 1)) ?_ hneg1'
      have hmul := mul_le_mul_of_nonneg_left htp (mul_nonneg (le_of_lt h12α) h1α)
      linarith
  · have hs2 : 2 ≤ s := by omega
    simp only [hs2, ↓reduceIte] at hneg1' ⊢
    by_cases h12α : 0 ≤ 1 - 2 * α
    · -- A(l) = α Q(l, s-2) + (1 - 2α) Q(l, s-1), B(l) = (1 - α) Q(l, s)
      set A₁ := α * Q l₁ (s - 2) + (1 - 2 * α) * Q l₁ (s - 1)
      set B₁ := (1 - α) * Q l₁ s
      set A₂ := α * Q l₂ (s - 2) + (1 - 2 * α) * Q l₂ (s - 1)
      set B₂ := (1 - α) * Q l₂ s
      have htpA := hQ_tp2 (s - 2) s (by omega)
      have htpB := hQ_tp2 (s - 1) s (by omega)
      have hcross : B₁ * A₂ ≤ A₁ * B₂ := by
        have h1 := mul_le_mul_of_nonneg_left htpA (mul_nonneg hα0 h1α)
        have h2 := mul_le_mul_of_nonneg_left htpB (mul_nonneg h12α h1α)
        simp only [A₁, B₁, A₂, B₂]; linarith
      exact tp2_sign_crossing
        (add_nonneg (mul_nonneg hα0 (hQ_nn l₁ (s - 2))) (mul_nonneg h12α (hQ_nn l₁ (s - 1))))
        (mul_nonneg h1α (hQ_nn l₁ s))
        (add_nonneg (mul_nonneg hα0 (hQ_nn l₂ (s - 2))) (mul_nonneg h12α (hQ_nn l₂ (s - 1))))
        (mul_nonneg h1α (hQ_nn l₂ s))
        hcross hneg1'
    · -- A(l) = α Q(l, s-2), B(l) = (2α - 1) Q(l, s-1) + (1 - α) Q(l, s)
      have h2α1 : 0 ≤ 2 * α - 1 := by linarith
      set A₁ := α * Q l₁ (s - 2)
      set B₁ := (2 * α - 1) * Q l₁ (s - 1) + (1 - α) * Q l₁ s
      set A₂ := α * Q l₂ (s - 2)
      set B₂ := (2 * α - 1) * Q l₂ (s - 1) + (1 - α) * Q l₂ s
      have htpA := hQ_tp2 (s - 2) (s - 1) (by omega)
      have htpB := hQ_tp2 (s - 2) s (by omega)
      have hcross : B₁ * A₂ ≤ A₁ * B₂ := by
        have h1 := mul_le_mul_of_nonneg_left htpA (mul_nonneg hα0 h2α1)
        have h2 := mul_le_mul_of_nonneg_left htpB (mul_nonneg hα0 h1α)
        simp only [A₁, B₁, A₂, B₂]; linarith
      have hneg1'' : A₁ - B₁ < 0 := by simp only [A₁, B₁]; linarith
      have hres := tp2_sign_crossing
        (mul_nonneg hα0 (hQ_nn l₁ (s - 2)))
        (add_nonneg (mul_nonneg h2α1 (hQ_nn l₁ (s - 1))) (mul_nonneg h1α (hQ_nn l₁ s)))
        (mul_nonneg hα0 (hQ_nn l₂ (s - 2)))
        (add_nonneg (mul_nonneg h2α1 (hQ_nn l₂ (s - 1))) (mul_nonneg h1α (hQ_nn l₂ s)))
        hcross hneg1''
      have hres' : α * Q l₂ (s - 2) - ((2 * α - 1) * Q l₂ (s - 1) + (1 - α) * Q l₂ s) ≤ 0 := hres
      linarith

/-- Discrete unimodal endpoint lemma: if `x` has no strict-decrease followed by strict-increase
    on `{0, ..., m - 1}`, `∑_{r < m} x(r) ≥ 0`, and `x(m - 1) ≥ 0`, then every suffix sum
    `∑_{r = ell}^{m - 1} x(r) ≥ 0`. -/
lemma unimodal_tail_sum_nonneg {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℝ)
    (hunim : ∀ i j : ℕ, i < j → j + 1 < m → x (i + 1) < x i → x (j + 1) ≤ x j)
    (hsum : 0 ≤ ∑ r ∈ Finset.range m, x r) (hlast : 0 ≤ x (m - 1)) :
    ∀ ell ≤ m, 0 ≤ ∑ r ∈ Finset.Ico ell m, x r := by
  intro ell hell
  by_cases hall : ∀ r ∈ Finset.Ico ell m, 0 ≤ x r
  · exact Finset.sum_nonneg hall
  · push Not at hall
    obtain ⟨r₀, hr₀_mem, hr₀_neg⟩ := hall
    rcases Finset.mem_Ico.mp hr₀_mem with ⟨hell_r0, hr0_lt⟩
    -- Every step i < r₀ satisfies x i ≤ x (i + 1), otherwise x would decrease from r₀ to m - 1
    have hinc : ∀ i < r₀, x i ≤ x (i + 1) := by
      intro i hi
      by_contra hdec
      push Not at hdec
      have hdown : ∀ t, r₀ + t ≤ m - 1 → x (r₀ + t) ≤ x r₀ := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
            intro ht
            have hstep := hunim i (r₀ + t) (by omega) (by omega) hdec
            have hprev := ih (by omega)
            rw [Nat.add_assoc] at hstep
            linarith
      have hm1 := hdown (m - 1 - r₀) (by omega)
      rw [show r₀ + (m - 1 - r₀) = m - 1 by omega] at hm1
      linarith
    have hle_r0 : ∀ r ≤ r₀, x r ≤ x r₀ := by
      intro r hr
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
      have haux : ∀ k, r + k ≤ r₀ → x r ≤ x (r + k) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hinc (r + k) (by omega)
            rw [← Nat.add_assoc]; linarith
      rw [hd]; exact haux d (by omega)
    have hpref_nonpos : ∑ r ∈ Finset.range ell, x r ≤ 0 := by
      refine Finset.sum_nonpos fun r hr => ?_
      have hrl : r < ell := Finset.mem_range.mp hr
      linarith [hle_r0 r (by omega)]
    have hsplit :
        (∑ r ∈ Finset.range ell, x r) + (∑ r ∈ Finset.Ico ell m, x r) =
          ∑ r ∈ Finset.range m, x r := by
      have hdisj : Disjoint (Finset.range ell) (Finset.Ico ell m) := by
        refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
        have := Finset.mem_range.mp h1
        have := (Finset.mem_Ico.mp h2).1
        omega
      have hunion : Finset.range ell ∪ Finset.Ico ell m = Finset.range m := by
        ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_union hdisj, hunion]
    linarith

/-- **Main Theorem 3 (3b-ii):** Exact 2-constraint IC reduction for every `1 ≤ k ≤ m` and every
    randomized `k`-audit threshold contract `(s, α)`. -/
theorem two_constraint_reduction_3b {m k s : ℕ} {P : IdenticalParams} {B α : ℝ}
    {C : NonAdaptiveContract m} (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hB0 : 0 ≤ B)
    (_hCvalid : C.Valid (uniformAuditFamily m k)) (hT : IsThresholdContract k B s α C) :
    C.ImplementsFullEffort (P.toMultitask m) ↔
      ((P.toMultitask m).shirkCost ∅ ≤
          C.expectedPay (P.toMultitask m) Finset.univ - C.expectedPay (P.toMultitask m) ∅) ∧
      (∃ i : Fin m, (P.toMultitask m).shirkCost (Finset.univ.erase i) ≤
          C.expectedPay (P.toMultitask m) Finset.univ -
            C.expectedPay (P.toMultitask m) (Finset.univ.erase i)) := by
  have hm1 : 1 ≤ m := le_trans hk1 hkm
  constructor
  · intro hIC
    refine ⟨hIC ∅, ⟨⟨0, by omega⟩, hIC (Finset.univ.erase ⟨0, by omega⟩)⟩⟩
  · rintro ⟨hfull, ⟨i₀, hsingle⟩⟩
    set g : ℕ → ℝ := fun l =>
      B * (α * hyperBinomTail m k l P.p P.q s + (1 - α) * hyperBinomTail m k l P.p P.q (s + 1))
    have hpay : ∀ S : Finset (Fin m), C.expectedPay (P.toMultitask m) S = g S.card :=
      fun S => thresholdContract_expectedPay hkm hT S
    have hshirk : ∀ S : Finset (Fin m),
        (P.toMultitask m).shirkCost S = ((m - S.card : ℕ) : ℝ) * P.c := by
      intro S
      unfold MultitaskInstance.shirkCost IdenticalParams.toMultitask
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hcu : (Finset.univ : Finset (Fin m)).card = m := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hce : (Finset.univ.erase i₀ : Finset (Fin m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), hcu]
    have h0 : (m : ℝ) * P.c ≤ g m - g 0 := by
      rw [hshirk ∅, hpay Finset.univ, hpay ∅, hcu, Finset.card_empty, Nat.sub_zero] at hfull
      exact hfull
    have hm1_ic : P.c ≤ g m - g (m - 1) := by
      rw [hshirk (Finset.univ.erase i₀), hpay Finset.univ, hpay (Finset.univ.erase i₀),
          hcu, hce, show m - (m - 1) = 1 by omega] at hsingle
      simpa using hsingle
    set x : ℕ → ℝ := fun r => g (r + 1) - g r - P.c
    have htele : ∀ ell ≤ m, ∑ r ∈ Finset.Ico ell m, x r = g m - g ell - ((m - ell : ℕ) : ℝ) * P.c := by
      intro ell hell
      have hsum_diff : ∀ b : ℕ, ell ≤ b → ∑ r ∈ Finset.Ico ell b, (g (r + 1) - g r) = g b - g ell := by
        intro b
        induction b with
        | zero =>
            intro hb
            have h0 : ell = 0 := Nat.le_zero.mp hb
            subst h0; simp
        | succ b ih =>
            intro hb
            rcases eq_or_lt_of_le hb with rfl | hlt
            · simp
            · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
              ring
      calc
        ∑ r ∈ Finset.Ico ell m, x r
            = (∑ r ∈ Finset.Ico ell m, (g (r + 1) - g r)) - ∑ _r ∈ Finset.Ico ell m, P.c := by
              simp only [x, Finset.sum_sub_distrib]
        _ = g m - g ell - ((m - ell : ℕ) : ℝ) * P.c := by
              rw [hsum_diff m hell, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsum0 : 0 ≤ ∑ r ∈ Finset.range m, x r := by
      have hEq : Finset.range m = Finset.Ico 0 m := by
        ext r; simp only [Finset.mem_range, Finset.mem_Ico]; omega
      rw [hEq, htele 0 (Nat.zero_le m), Nat.sub_zero]
      linarith
    have hlast : 0 ≤ x (m - 1) := by
      simp only [x, show m - 1 + 1 = m by omega]
      linarith
    have hunim : ∀ i j : ℕ, i < j → j + 1 < m → x (i + 1) < x i → x (j + 1) ≤ x j := by
      intro i j hij hjm hneg
      have hcc := threshold_convex_then_concave hk1 hkm hT.1 hP.2.1 (le_of_lt hP.2.2.1)
        hP.2.2.2 hB0 hT.2.1 hT.2.2.1 i j hij (by omega) (by simp only [x] at hneg; linarith)
      simp only [x]; linarith
    have hall := unimodal_tail_sum_nonneg hm1 x hunim hsum0 hlast
    intro S
    have hSm : S.card ≤ m := by
      have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
    have hS := hall S.card hSm
    rw [htele S.card hSm] at hS
    rw [hshirk S, hpay Finset.univ, hpay S, hcu]
    linarith

end AuditedMultitask

end
