module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 4: Russo–Abel Binomial-Mode Barrier & Stirling-Free Peak Bound (Thm 2b)

Proves `MainTheorem2Spec (2b)`:
- Basic Binomial PMF / peak / TV identities, mediant monotonicity
  `(n + 1) * b*(n, p) ≤ (n + 2) * b*(n + 1, p)`, and Binomial TV monotonicity in `k`.
- Stirling-free algebraic peak bound `b*(n, p) ≤ 2 / √(n p (1 - p) + 1)` for all
  `n : ℕ`, `p ∈ [0, 1]` via exact exponential/logarithmic monotonicity of `u(m)` and `v(m)`.
- Binomial unimodality, discrete Russo–Abel identity, non-adaptive `Min-Budget` barrier
  `B ≥ max(mc / (k (p - q) b*(k - 1, p)), mc / TV(Bin(k, p), Bin(k, q)))` without assuming
  monotonicity of `t`, and exact-`k` AoN exponential budget barrier `B ≥ mc / (p^k - q^k)`.
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Basic Binomial PMF, Peak, Mediant Monotonicity & TV Monotonicity -/

lemma binomPMF_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomPMF n p j := by
  unfold binomPMF
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

lemma binomPMF_eq_zero_of_gt (n : ℕ) (p : ℝ) {j : ℕ} (hj : n < j) :
    binomPMF n p j = 0 := by
  unfold binomPMF
  rw [Nat.choose_eq_zero_of_lt hj]
  simp

lemma binomPMF_sum_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), binomPMF n p j = 1 := by
  have h := add_pow p (1 - p) n
  have h1 : (p + (1 - p)) ^ n = 1 := by ring_nf
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomPMF
  ring

lemma le_maxOnRange (f : ℕ → ℝ) : ∀ (n j : ℕ), j ≤ n → f j ≤ maxOnRange f n
  | 0, j, hj => by
      have : j = 0 := Nat.le_zero.mp hj
      subst this; exact le_refl _
  | n + 1, j, hj => by
      simp only [maxOnRange]
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact le_max_right _ _
      · exact le_trans (le_maxOnRange f n j (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

lemma maxOnRange_le_iff (f : ℕ → ℝ) (c : ℝ) :
    ∀ n : ℕ, maxOnRange f n ≤ c ↔ ∀ j ≤ n, f j ≤ c
  | 0 => by
      simp only [maxOnRange]
      constructor
      · intro h j hj; rw [Nat.le_zero.mp hj]; exact h
      · intro h; exact h 0 (le_refl 0)
  | n + 1 => by
      simp only [maxOnRange, max_le_iff, maxOnRange_le_iff f c n]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact h2
        · exact h1 j (Nat.lt_succ_iff.mp hlt)
      · intro h
        exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (n + 1) (le_refl _)⟩

lemma exists_eq_maxOnRange (f : ℕ → ℝ) :
    ∀ n : ℕ, ∃ j ≤ n, maxOnRange f n = f j
  | 0 => ⟨0, le_refl 0, rfl⟩
  | n + 1 => by
      rcases exists_eq_maxOnRange f n with ⟨j, hj, hEq⟩
      simp only [maxOnRange]
      rcases le_total (maxOnRange f n) (f (n + 1)) with hle | hle
      · exact ⟨n + 1, le_refl _, max_eq_right hle⟩
      · exact ⟨j, Nat.le_succ_of_le hj, (max_eq_left hle).trans hEq⟩

lemma binomPMF_le_binomPeak {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    binomPMF n p j ≤ binomPeak n p := by
  by_cases hj : j ≤ n
  · exact le_maxOnRange (binomPMF n p) n j hj
  · rw [binomPMF_eq_zero_of_gt n p (Nat.lt_of_not_ge hj)]
    exact le_trans (binomPMF_nonneg n hp0 hp1 0) (le_maxOnRange (binomPMF n p) n 0 (Nat.zero_le n))

lemma binomPMF_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    binomPMF n p j ≤ 1 := by
  by_cases hj : j ≤ n
  · rw [← binomPMF_sum_one n p]
    exact Finset.single_le_sum (fun i _ => binomPMF_nonneg n hp0 hp1 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [binomPMF_eq_zero_of_gt n p (Nat.lt_of_not_ge hj)]
    exact zero_le_one

lemma binomPeak_pos (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < binomPeak n p := by
  have hsum : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * binomPeak n p := by
    calc
      (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), binomPMF n p j := (binomPMF_sum_one n p).symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), binomPeak n p :=
          Finset.sum_le_sum fun j _ => binomPMF_le_binomPeak hp0 hp1 j
      _ = ((n + 1 : ℕ) : ℝ) * binomPeak n p := by simp
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  nlinarith

/-- Core exact mediant identity for Binomial PMFs (coefficients independent of `p`!). -/
lemma binomPMF_mediant (n : ℕ) (p : ℝ) {j : ℕ} (hj : j ≤ n) :
    ((n + 1 : ℕ) : ℝ) * binomPMF n p j =
      ((n + 1 - j : ℕ) : ℝ) * binomPMF (n + 1) p j +
      ((j + 1 : ℕ) : ℝ) * binomPMF (n + 1) p (j + 1) := by
  have hchoose1 : (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
    have h := Nat.add_one_mul_choose_eq n j
    linarith
  have hchoose2 : (n + 1 - j) * Nat.choose (n + 1) j = (n + 1) * Nat.choose n j := by
    have h := Nat.add_one_mul_choose_eq n (n - j)
    have hsub : n - j + 1 = n + 1 - j := by omega
    rw [hsub] at h
    have hsym1 : Nat.choose (n + 1) (n + 1 - j) = Nat.choose (n + 1) j :=
      Nat.choose_symm (by omega)
    have hsym2 : Nat.choose n (n - j) = Nat.choose n j :=
      Nat.choose_symm hj
    rw [hsym1, hsym2] at h
    linarith
  have hc1 : ((j + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (j + 1) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hchoose1
  have hc2 : ((n + 1 - j : ℕ) : ℝ) * (Nat.choose (n + 1) j : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hchoose2
  have hpow1 : (1 - p) ^ (n + 1 - j) = (1 - p) ^ (n - j) * (1 - p) := by
    have hexp1 : n + 1 - j = (n - j) + 1 := by omega
    rw [hexp1, pow_succ]
  have hpow2 : (1 - p) ^ (n + 1 - (j + 1)) = (1 - p) ^ (n - j) := by
    have hexp2 : n + 1 - (j + 1) = n - j := by omega
    rw [hexp2]
  unfold binomPMF
  rw [hpow1, hpow2, pow_succ]
  have hT1 : ((n + 1 - j : ℕ) : ℝ) * ((Nat.choose (n + 1) j : ℝ) * p ^ j * ((1 - p) ^ (n - j) * (1 - p))) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) * (1 - p) := by
    calc
      ((n + 1 - j : ℕ) : ℝ) * ((Nat.choose (n + 1) j : ℝ) * p ^ j * ((1 - p) ^ (n - j) * (1 - p)))
          = (((n + 1 - j : ℕ) : ℝ) * (Nat.choose (n + 1) j : ℝ)) * p ^ j * (1 - p) ^ (n - j) * (1 - p) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) * (1 - p) := by rw [hc2]
  have hT2 : ((j + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - j)) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) * p ^ j * p * (1 - p) ^ (n - j) := by
    calc
      ((j + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - j))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (j + 1) : ℝ)) * p ^ j * p * (1 - p) ^ (n - j) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) * p ^ j * p * (1 - p) ^ (n - j) := by rw [hc1]
  rw [hT1, hT2]
  ring

/-- Two-line mediant monotonicity: `(n + 1) * b*(n, p) ≤ (n + 2) * b*(n + 1, p)`. -/
lemma binomPeak_mediant_step (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((n + 1 : ℕ) : ℝ) * binomPeak n p ≤ ((n + 2 : ℕ) : ℝ) * binomPeak (n + 1) p := by
  rcases exists_eq_maxOnRange (binomPMF n p) n with ⟨j, hj, hEq⟩
  change ((n + 1 : ℕ) : ℝ) * maxOnRange (binomPMF n p) n ≤ _
  rw [hEq, binomPMF_mediant n p hj]
  have h1 := binomPMF_le_binomPeak (n := n + 1) hp0 hp1 j
  have h2 := binomPMF_le_binomPeak (n := n + 1) hp0 hp1 (j + 1)
  have hnn1 : (0 : ℝ) ≤ ((n + 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hadd : ((n + 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
    have hnat : (n + 1 - j) + (j + 1) = n + 2 := by omega
    exact_mod_cast hnat
  have hm1 := mul_le_mul_of_nonneg_left h1 hnn1
  have hm2 := mul_le_mul_of_nonneg_left h2 hnn2
  calc
    ((n + 1 - j : ℕ) : ℝ) * binomPMF (n + 1) p j + ((j + 1 : ℕ) : ℝ) * binomPMF (n + 1) p (j + 1)
        ≤ ((n + 1 - j : ℕ) : ℝ) * binomPeak (n + 1) p + ((j + 1 : ℕ) : ℝ) * binomPeak (n + 1) p :=
          add_le_add hm1 hm2
    _ = (((n + 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * binomPeak (n + 1) p := (add_mul _ _ _).symm
    _ = ((n + 2 : ℕ) : ℝ) * binomPeak (n + 1) p := by rw [hadd]

lemma binomPeak_mediant_mono {r k : ℕ} {p : ℝ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (r : ℝ) * binomPeak (r - 1) p ≤ (k : ℝ) * binomPeak (k - 1) p := by
  induction k, hrk using Nat.le_induction with
  | base => exact le_refl _
  | succ m hrm ih =>
      have hm1 : 1 ≤ m := le_trans hr1 hrm
      have hstep := binomPeak_mediant_step (m - 1) hp0 hp1
      have h1 : m - 1 + 1 = m := by omega
      have h2 : m - 1 + 2 = m + 1 := by omega
      have h3 : m + 1 - 1 = m := by omega
      rw [h1, h2] at hstep
      rw [h3]
      exact le_trans ih hstep

lemma binomTV_pos {k : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hq0 : 0 ≤ q) (hqp : q < p) :
    0 < binomTV k p q := by
  unfold binomTV
  have hterm : 0 < |binomPMF k p k - binomPMF k q k| := by
    unfold binomPMF
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    have hlt : q ^ k < p ^ k := pow_lt_pow_left₀ hqp hq0 (by omega)
    rw [abs_of_pos (sub_pos.mpr hlt)]
    linarith
  have hsum : |binomPMF k p k - binomPMF k q k| ≤
      ∑ j ∈ Finset.range (k + 1), |binomPMF k p j - binomPMF k q j| :=
    Finset.single_le_sum (f := fun j => |binomPMF k p j - binomPMF k q j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  linarith

/-- Data processing monotonicity of Binomial total variation distance: `TV_r ≤ TV_{r+1}`. -/
lemma binomTV_step (r : ℕ) (p q : ℝ) :
    binomTV r p q ≤ binomTV (r + 1) p q := by
  unfold binomTV
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have hmul :
      ((r + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (r + 1), |binomPMF r p j - binomPMF r q j| ≤
      ((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 2), |binomPMF (r + 1) p i - binomPMF (r + 1) q i| := by
    rw [Finset.mul_sum]
    have hle1 :
        ∑ j ∈ Finset.range (r + 1), ((r + 1 : ℕ) : ℝ) * |binomPMF r p j - binomPMF r q j| ≤
        ∑ j ∈ Finset.range (r + 1),
          (((r + 1 - j : ℕ) : ℝ) * |binomPMF (r + 1) p j - binomPMF (r + 1) q j| +
           ((j + 1 : ℕ) : ℝ) * |binomPMF (r + 1) p (j + 1) - binomPMF (r + 1) q (j + 1)|) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp_eq := binomPMF_mediant r p hjr
      have hq_eq := binomPMF_mediant r q hjr
      have hdiff : ((r + 1 : ℕ) : ℝ) * (binomPMF r p j - binomPMF r q j) =
          ((r + 1 - j : ℕ) : ℝ) * (binomPMF (r + 1) p j - binomPMF (r + 1) q j) +
          ((j + 1 : ℕ) : ℝ) * (binomPMF (r + 1) p (j + 1) - binomPMF (r + 1) q (j + 1)) := by
        linarith
      have h1 : ((r + 1 : ℕ) : ℝ) * |binomPMF r p j - binomPMF r q j| =
          |((r + 1 : ℕ) : ℝ) * (binomPMF r p j - binomPMF r q j)| := by
        rw [abs_mul, abs_of_pos hr_pos]
      rw [h1, hdiff]
      calc
        |((r + 1 - j : ℕ) : ℝ) * (binomPMF (r + 1) p j - binomPMF (r + 1) q j) +
         ((j + 1 : ℕ) : ℝ) * (binomPMF (r + 1) p (j + 1) - binomPMF (r + 1) q (j + 1))|
            ≤ |((r + 1 - j : ℕ) : ℝ) * (binomPMF (r + 1) p j - binomPMF (r + 1) q j)| +
              |((j + 1 : ℕ) : ℝ) * (binomPMF (r + 1) p (j + 1) - binomPMF (r + 1) q (j + 1))| :=
              abs_add_le _ _
        _ = ((r + 1 - j : ℕ) : ℝ) * |binomPMF (r + 1) p j - binomPMF (r + 1) q j| +
            ((j + 1 : ℕ) : ℝ) * |binomPMF (r + 1) p (j + 1) - binomPMF (r + 1) q (j + 1)| := by
              rw [abs_mul, abs_mul,
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r + 1 - j)),
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j + 1))]
    let d : ℕ → ℝ := fun i => |binomPMF (r + 1) p i - binomPMF (r + 1) q i|
    have hreidx :
        ∑ j ∈ Finset.range (r + 1), (((r + 1 - j : ℕ) : ℝ) * d j + ((j + 1 : ℕ) : ℝ) * d (j + 1)) =
        ((r + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (r + 2), d i := by
      rw [Finset.sum_add_distrib]
      have hA : ∑ j ∈ Finset.range (r + 1), ((r + 1 - j : ℕ) : ℝ) * d j =
          ∑ i ∈ Finset.range (r + 2), ((r + 1 - i : ℕ) : ℝ) * d i := by
        symm
        rw [Finset.sum_range_succ]
        simp
      have hB : ∑ j ∈ Finset.range (r + 1), ((j + 1 : ℕ) : ℝ) * d (j + 1) =
          ∑ i ∈ Finset.range (r + 2), (i : ℝ) * d i := by
        symm
        rw [Finset.sum_range_succ']
        simp
      rw [hA, hB, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : ((r + 1 - i : ℕ) : ℝ) + (i : ℝ) = ((r + 1 : ℕ) : ℝ) := by
        have hnat : (r + 1 - i) + i = r + 1 := by omega
        exact_mod_cast hnat
      rw [← add_mul, hcast]
    exact le_trans hle1 (le_of_eq hreidx)
  have hle := le_of_mul_le_mul_left hmul hr_pos
  linarith

lemma binomTV_mono {r k : ℕ} (hrk : r ≤ k) (p q : ℝ) :
    binomTV r p q ≤ binomTV k p q := by
  induction k, hrk using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih => exact le_trans ih (binomTV_step m p q)

/-! ### 2. Stirling-Free Algebraic Binomial Peak Bound (`b*(n, p) ≤ 2 / √(n p (1 - p) + 1)`) -/

/-- Elementary exponential bound: `(1 - y) exp(2 y) ≤ 1 + y` for all `y ≥ 0`. -/
private lemma one_sub_mul_exp_two_le {y : ℝ} (hy : 0 ≤ y) :
    (1 - y) * Real.exp (2 * y) ≤ 1 + y := by
  let h : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) y,
      HasDerivAt h (t * (Real.exp t - Real.exp (-t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simp only [Function.comp_def] at hc
      convert hc using 1
      ring
    have h3 : HasDerivAt (fun s => 1 - s) (-1) t := by
      have hc : HasDerivAt (fun s => (1 : ℝ) - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert hc using 1
      ring
    have h4 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hprod1 := h1.mul h2
    have hprod2 := h3.mul h4
    convert hprod1.sub hprod2 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) y := interior_subset ht
      rw [(hderiv t htIcc).deriv]
      have ht0 : 0 ≤ t := htIcc.1
      have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
  have h0y : h 0 ≤ h y := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at h0y
  have hy_ineq : (1 - y) * Real.exp y ≤ (1 + y) * Real.exp (-y) := by
    simp only [h] at h0y; linarith
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hmul := mul_le_mul_of_nonneg_right hy_ineq (le_of_lt hexp_pos)
  have hL : (1 - y) * Real.exp y * Real.exp y = (1 - y) * Real.exp (2 * y) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR : (1 + y) * Real.exp (-y) * Real.exp y = 1 + y := by
    rw [mul_assoc, ← Real.exp_add]; simp
  linarith

/-- Elementary logarithmic bound: `(1 + z) log(1 + z) - (1 - z) log(1 - z) ≤ 2 z` for `0 ≤ z < 1`. -/
private lemma log_sym_le_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 + z) * Real.log (1 + z) - (1 - z) * Real.log (1 - z) ≤ 2 * z := by
  let H : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt H (Real.log (1 + t) + Real.log (1 - t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have d2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hc := (Real.hasDerivAt_log ht1).comp t d1
      simp only [Function.comp_def] at hc
      convert hc using 1
      ring
    have d3 : HasDerivAt (fun s => 1 - s) (-1) t := by
      have hc : HasDerivAt (fun s => (1 : ℝ) - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert hc using 1
      ring
    have d4 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hc := (Real.hasDerivAt_log ht2).comp t d3
      simp only [Function.comp_def] at hc
      convert hc using 1
      ring
    have d5 : HasDerivAt (fun s => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hp1 := d1.mul d2
    have hp2 := d3.mul d4
    convert (hp1.sub hp2).sub d5 using 1
    field_simp [ht1, ht2]
    ring
  have hanti : AntitoneOn H (Set.Icc (0 : ℝ) z) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 z) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) z := interior_subset ht
      rw [(hderiv t htIcc).deriv]
      have hp1 : 0 < 1 + t := by linarith [htIcc.1]
      have hp2 : 0 < 1 - t := by linarith [htIcc.2]
      rw [← Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
      refine Real.log_nonpos (by nlinarith) ?_
      nlinarith [sq_nonneg t]
  have h0z : H z ≤ H 0 := hanti (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
  have h0 : H 0 = 0 := by simp [H]
  simp only [H] at h0z
  linarith

/-- Upper factorial envelope `v(m) = (m!)^2 (2 e)^{2m} / (2m + 2)^{2m + 1}` is antitone, `≤ 1/2`. -/
private lemma factorial_v_le_half :
    ∀ m : ℕ, ((Nat.factorial m : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * m)) /
      ((2 * m + 2 : ℝ) ^ (2 * m + 1)) ≤ 1 / 2
  | 0 => by norm_num
  | m + 1 => by
      have ih := factorial_v_le_half m
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hden0 : 0 < (2 * (m : ℝ) + 2) := by linarith
      have hden1 : 0 < (2 * ((m + 1 : ℕ) : ℝ) + 2) := by push_cast; linarith
      let y : ℝ := 1 / (2 * (m : ℝ) + 3)
      have hy0 : 0 ≤ y := by positivity
      have hexp := one_sub_mul_exp_two_le hy0
      have h1my : 0 < 1 - y := by
        simp only [y]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hrat : (1 + y) / (1 - y) = (2 * (m : ℝ) + 4) / (2 * (m : ℝ) + 2) := by
        rw [div_eq_div_iff (ne_of_gt h1my) (ne_of_gt hden0)]
        simp only [y]
        field_simp [show (2 * (m : ℝ) + 3) ≠ 0 by linarith]
        ring
      have hexp_le : Real.exp (2 * y) ≤ (2 * (m : ℝ) + 4) / (2 * (m : ℝ) + 2) := by
        rw [← hrat]
        exact (le_div_iff₀ h1my).mpr (by linarith)
      have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_le (2 * m + 3)
      have hLpow : Real.exp (2 * y) ^ (2 * m + 3) = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        simp only [y]
        push_cast
        field_simp [show (2 * (m : ℝ) + 3) ≠ 0 by linarith]
      rw [hLpow, div_pow] at hpow
      have hstep :
          ((Nat.factorial (m + 1) : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * (m + 1))) /
            ((2 * ((m + 1 : ℕ) : ℝ) + 2) ^ (2 * (m + 1) + 1)) ≤
          ((Nat.factorial m : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * m)) /
            ((2 * (m : ℝ) + 2) ^ (2 * m + 1)) := by
        have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hcast : (2 * ((m + 1 : ℕ) : ℝ) + 2) = 2 * (m : ℝ) + 4 := by push_cast; ring
        have hexp_split : (2 * Real.exp 1) ^ (2 * (m + 1)) =
            (2 * Real.exp 1) ^ (2 * m) * (4 * Real.exp 1 ^ 2) := by
          have : 2 * (m + 1) = 2 * m + 2 := by ring
          rw [this, pow_add]; ring
        have hpos1 : 0 < (2 * (m : ℝ) + 4) ^ (2 * m + 3) := pow_pos (by linarith) _
        have hpos2 : 0 < (2 * (m : ℝ) + 2) ^ (2 * m + 1) := pow_pos hden0 _
        have hpos3 : 0 < (2 * (m : ℝ) + 2) ^ (2 * m + 3) := pow_pos hden0 _
        have he2_le : Real.exp 1 ^ 2 * (2 * (m : ℝ) + 2) ^ (2 * m + 3) ≤
            (2 * (m : ℝ) + 4) ^ (2 * m + 3) := (le_div_iff₀ hpos3).mp hpow
        have hpow_rel : (2 * (m : ℝ) + 2) ^ (2 * m + 3) =
            (2 * (m : ℝ) + 2) ^ (2 * m + 1) * (4 * ((m : ℝ) + 1) ^ 2) := by
          have : 2 * m + 3 = (2 * m + 1) + 2 := by ring
          rw [this, pow_add]; ring
        rw [hpow_rel] at he2_le
        have hexp_eq : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
        rw [hfac, hcast, hexp_split, hexp_eq, div_le_div_iff₀ hpos1 hpos2]
        have hfac_nn : 0 ≤ (Nat.factorial m : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * m) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left he2_le hfac_nn]
      exact le_trans hstep ih

/-- Lower factorial envelope `u(m) = (m!)^2 (2 e)^{2m} / (2m + 1)^{2m + 1}` is monotone, `≥ 1`. -/
private lemma one_le_factorial_u :
    ∀ m : ℕ, 1 ≤ ((Nat.factorial m : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * m)) /
      ((2 * m + 1 : ℝ) ^ (2 * m + 1))
  | 0 => by norm_num
  | m + 1 => by
      have ih := one_le_factorial_u m
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h2m1 : 0 < 2 * (m : ℝ) + 1 := by linarith
      have h2m2 : 0 < 2 * (m : ℝ) + 2 := by linarith
      have h2m3 : 0 < 2 * (m : ℝ) + 3 := by linarith
      let z : ℝ := 1 / (2 * (m : ℝ) + 2)
      have hz0 : 0 ≤ z := by positivity
      have hz1 : z < 1 := by
        simp only [z]; rw [div_lt_one h2m2]; linarith
      have hlog := log_sym_le_two_mul hz0 hz1
      have h1pz : 1 + z = (2 * (m : ℝ) + 3) / (2 * (m : ℝ) + 2) := by
        simp only [z]; field_simp [ne_of_gt h2m2]; ring
      have h1mz : 1 - z = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
        simp only [z]; field_simp [ne_of_gt h2m2]; ring
      rw [h1pz, h1mz, Real.log_div (ne_of_gt h2m3) (ne_of_gt h2m2),
          Real.log_div (ne_of_gt h2m1) (ne_of_gt h2m2)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h2m2)
      have hlog_simp :
          (2 * (m : ℝ) + 3) * Real.log (2 * (m : ℝ) + 3) -
          (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 1) -
          2 * Real.log (2 * (m : ℝ) + 2) ≤ 2 := by
        have hL : (2 * (m : ℝ) + 2) *
            ((2 * (m : ℝ) + 3) / (2 * (m : ℝ) + 2) * (Real.log (2 * (m : ℝ) + 3) - Real.log (2 * (m : ℝ) + 2)) -
             (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (Real.log (2 * (m : ℝ) + 1) - Real.log (2 * (m : ℝ) + 2))) =
            (2 * (m : ℝ) + 3) * Real.log (2 * (m : ℝ) + 3) -
            (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 1) -
            2 * Real.log (2 * (m : ℝ) + 2) := by
          field_simp [ne_of_gt h2m2]; ring
        have hR : (2 * (m : ℝ) + 2) * (2 * z) = 2 := by
          simp only [z]; field_simp [ne_of_gt h2m2]
        linarith
      have hlog_pow :
          Real.log ((2 * (m : ℝ) + 3) ^ (2 * m + 3) /
            ((2 * (m : ℝ) + 1) ^ (2 * m + 1) * (2 * (m : ℝ) + 2) ^ 2)) ≤ 2 := by
        have hp1 : (2 * (m : ℝ) + 3) ^ (2 * m + 3) ≠ 0 := ne_of_gt (pow_pos h2m3 _)
        have hp2 : (2 * (m : ℝ) + 1) ^ (2 * m + 1) ≠ 0 := ne_of_gt (pow_pos h2m1 _)
        have hp3 : (2 * (m : ℝ) + 2) ^ 2 ≠ 0 := ne_of_gt (pow_pos h2m2 _)
        rw [Real.log_div hp1 (mul_ne_zero hp2 hp3), Real.log_mul hp2 hp3,
            Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast at hlog_simp ⊢
        linarith
      have hexp_le := Real.exp_le_exp.mpr hlog_pow
      have hpos_num : 0 < (2 * (m : ℝ) + 3) ^ (2 * m + 3) /
          ((2 * (m : ℝ) + 1) ^ (2 * m + 1) * (2 * (m : ℝ) + 2) ^ 2) := by positivity
      rw [Real.exp_log hpos_num] at hexp_le
      have hpos_den : 0 < (2 * (m : ℝ) + 1) ^ (2 * m + 1) * (2 * (m : ℝ) + 2) ^ 2 := by positivity
      have hcore : (2 * (m : ℝ) + 3) ^ (2 * m + 3) ≤
          Real.exp 1 ^ 2 * ((2 * (m : ℝ) + 1) ^ (2 * m + 1) * (2 * (m : ℝ) + 2) ^ 2) := by
        have h1 := (div_le_iff₀ hpos_den).mp hexp_le
        have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he2] at h1
        linarith
      have hstep :
          ((Nat.factorial m : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * m)) /
            ((2 * (m : ℝ) + 1) ^ (2 * m + 1)) ≤
          ((Nat.factorial (m + 1) : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * (m + 1))) /
            ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (2 * (m + 1) + 1)) := by
        have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hcast : (2 * ((m + 1 : ℕ) : ℝ) + 1) = 2 * (m : ℝ) + 3 := by push_cast; ring
        have hexp_split : (2 * Real.exp 1) ^ (2 * (m + 1)) =
            (2 * Real.exp 1) ^ (2 * m) * (4 * Real.exp 1 ^ 2) := by
          have : 2 * (m + 1) = 2 * m + 2 := by ring
          rw [this, pow_add]; ring
        have hpos1 : 0 < (2 * (m : ℝ) + 1) ^ (2 * m + 1) := pow_pos h2m1 _
        have hpos2 : 0 < (2 * (m : ℝ) + 3) ^ (2 * m + 3) := pow_pos h2m3 _
        have hexp_eq : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
        rw [hfac, hcast, hexp_split, hexp_eq, div_le_div_iff₀ hpos1 hpos2]
        have hfac_nn : 0 ≤ (Nat.factorial m : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * m) := by positivity
        have hmul_core := mul_le_mul_of_nonneg_left hcore hfac_nn
        have hsq : (2 * (m : ℝ) + 2) ^ 2 = 4 * ((m : ℝ) + 1) ^ 2 := by ring
        rw [hsq] at hmul_core
        nlinarith
      exact le_trans ih hstep

/-- Weighted AM-GM for `p^a (1 - p)^b` proved in 6 lines from `Real.add_one_le_exp`. -/
private lemma pow_mul_one_sub_pow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ a * (1 - p) ^ b ≤ ((a : ℝ) ^ a * (b : ℝ) ^ b) / (((a + b : ℕ) : ℝ) ^ (a + b)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by push_cast; linarith
  let q : ℝ := (a : ℝ) / ((a + b : ℕ) : ℝ)
  have hq_pos : 0 < q := div_pos ha_pos hab_pos
  have h1mq_eq : 1 - q = (b : ℝ) / ((a + b : ℕ) : ℝ) := by
    simp only [q]; push_cast; field_simp [ne_of_gt hab_pos]; ring
  have h1mq_pos : 0 < 1 - q := by rw [h1mq_eq]; exact div_pos hb_pos hab_pos
  have h1 : p / q ≤ Real.exp ((p - q) / q) := by
    have := Real.add_one_le_exp ((p - q) / q)
    have hEq : (p - q) / q + 1 = p / q := by field_simp [ne_of_gt hq_pos]; ring
    linarith
  have h2 : (1 - p) / (1 - q) ≤ Real.exp ((q - p) / (1 - q)) := by
    have := Real.add_one_le_exp ((q - p) / (1 - q))
    have hEq : (q - p) / (1 - q) + 1 = (1 - p) / (1 - q) := by
      field_simp [ne_of_gt h1mq_pos]; ring
    linarith
  have hp1_pow := pow_le_pow_left₀ (div_nonneg hp0 (le_of_lt hq_pos)) h1 a
  have hp2_pow := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hp1) (le_of_lt h1mq_pos)) h2 b
  have hmul := mul_le_mul hp1_pow hp2_pow (by positivity) (by positivity)
  have hexp_eq : Real.exp ((p - q) / q) ^ a * Real.exp ((q - p) / (1 - q)) ^ b = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    have hzero : (a : ℝ) * ((p - q) / q) + (b : ℝ) * ((q - p) / (1 - q)) = 0 := by
      rw [h1mq_eq]; simp only [q]
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hab_pos]
      ring
    rw [hzero, Real.exp_zero]
  rw [hexp_eq, div_pow p q, div_pow (1 - p) (1 - q)] at hmul
  have hden_pos : 0 < q ^ a * (1 - q) ^ b := by positivity
  have hres : p ^ a * (1 - p) ^ b ≤ q ^ a * (1 - q) ^ b := by
    have hrew : p ^ a / q ^ a * ((1 - p) ^ b / (1 - q) ^ b) =
        (p ^ a * (1 - p) ^ b) / (q ^ a * (1 - q) ^ b) := by ring
    rw [hrew, div_le_one hden_pos] at hmul
    exact hmul
  refine le_trans hres (le_of_eq ?_)
  rw [h1mq_eq]; simp only [q, div_pow, pow_add]
  ring

/-- Exact Stirling-free variance-weighted peak inequality: `n p (1 - p) b_{n, p}(j)^2 ≤ 1/4`. -/
lemma binomPMF_sq_mul_var_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {j : ℕ} (hj : j ≤ n) :
    (n : ℝ) * p * (1 - p) * (binomPMF n p j) ^ 2 ≤ 1 / 4 := by
  have h1 := pow_mul_one_sub_pow_le (a := 2 * j + 1) (b := 2 * (n - j) + 1)
    (by omega) (by omega) hp0 hp1
  have hab : 2 * j + 1 + (2 * (n - j) + 1) = 2 * n + 2 := by omega
  rw [hab] at h1
  have hpow : (n : ℝ) * p * (1 - p) * (binomPMF n p j) ^ 2 =
      (n : ℝ) * (Nat.choose n j : ℝ) ^ 2 * (p ^ (2 * j + 1) * (1 - p) ^ (2 * (n - j) + 1)) := by
    unfold binomPMF
    ring
  rw [hpow]
  have hstep1 :
      (n : ℝ) * (Nat.choose n j : ℝ) ^ 2 * (p ^ (2 * j + 1) * (1 - p) ^ (2 * (n - j) + 1)) ≤
      (n : ℝ) * (Nat.choose n j : ℝ) ^ 2 *
        (((2 * j + 1 : ℕ) : ℝ) ^ (2 * j + 1) * ((2 * (n - j) + 1 : ℕ) : ℝ) ^ (2 * (n - j) + 1) /
          (((2 * n + 2 : ℕ) : ℝ) ^ (2 * n + 2))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hch_nat : Nat.choose n j * (Nat.factorial j * Nat.factorial (n - j)) = Nat.factorial n := by
    have := Nat.choose_mul_factorial_mul_factorial hj
    linarith
  have hch : (Nat.choose n j : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ)) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (Nat.cast_pos.mpr (Nat.factorial_pos (n - j)))
    refine (eq_div_iff (ne_of_gt hfac_pos)).mpr ?_
    exact_mod_cast hch_nat
  let vn := ((Nat.factorial n : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * n)) / ((2 * (n : ℝ) + 2) ^ (2 * n + 1))
  let uj := ((Nat.factorial j : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * j)) / ((2 * (j : ℝ) + 1) ^ (2 * j + 1))
  let ur := ((Nat.factorial (n - j) : ℝ) ^ 2 * (2 * Real.exp 1) ^ (2 * (n - j))) /
    ((2 * ((n - j : ℕ) : ℝ) + 1) ^ (2 * (n - j) + 1))
  have hvn : vn ≤ 1 / 2 := factorial_v_le_half n
  have huj : 1 ≤ uj := one_le_factorial_u j
  have hur : 1 ≤ ur := one_le_factorial_u (n - j)
  have hident :
      (n : ℝ) * (Nat.choose n j : ℝ) ^ 2 *
        (((2 * j + 1 : ℕ) : ℝ) ^ (2 * j + 1) * ((2 * (n - j) + 1 : ℕ) : ℝ) ^ (2 * (n - j) + 1) /
          (((2 * n + 2 : ℕ) : ℝ) ^ (2 * n + 2))) =
      ((n : ℝ) / (2 * (n : ℝ) + 2)) * (vn / (uj * ur)) := by
    have he_eq : (2 * Real.exp 1) ^ (2 * n) =
        (2 * Real.exp 1) ^ (2 * j) * (2 * Real.exp 1) ^ (2 * (n - j)) := by
      rw [← pow_add]; congr 1; omega
    have hf1 : (Nat.factorial j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos j))
    have hf2 : (Nat.factorial (n - j) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos (n - j)))
    have he1 : (2 * Real.exp 1) ^ (2 * j) ≠ 0 := by positivity
    have he2 : (2 * Real.exp 1) ^ (2 * (n - j)) ≠ 0 := by positivity
    have hd1 : (2 * (j : ℝ) + 1) ^ (2 * j + 1) ≠ 0 := by positivity
    have hd2 : (2 * ((n - j : ℕ) : ℝ) + 1) ^ (2 * (n - j) + 1) ≠ 0 := by positivity
    have hd3 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hd4 : (2 * (n : ℝ) + 2) ^ (2 * n + 1) ≠ 0 := by positivity
    have hpow_n : ((2 * n + 2 : ℕ) : ℝ) ^ (2 * n + 2) =
        (2 * (n : ℝ) + 2) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) := by
      push_cast; rw [pow_succ]
    rw [hch, hpow_n]
    simp only [vn, uj, ur, he_eq]
    push_cast
    field_simp [hf1, hf2, he1, he2, hd1, hd2, hd3, hd4]
  rw [hident] at hstep1
  have hfrac : (n : ℝ) / (2 * (n : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hvn_nn : 0 ≤ vn := by positivity
  have hdiv_le : vn / (uj * ur) ≤ 1 / 2 := by
    have hprod : 1 ≤ uj * ur := by nlinarith
    have h1 : vn / (uj * ur) ≤ vn / 1 := div_le_div_of_nonneg_left hvn_nn zero_lt_one hprod
    linarith
  have hfinal : ((n : ℝ) / (2 * (n : ℝ) + 2)) * (vn / (uj * ur)) ≤ (1 / 2) * (1 / 2) :=
    mul_le_mul hfrac hdiv_le (by positivity) (by norm_num)
  linarith

/-- **Main Theorem (2b) Part 1:** Stirling-free algebraic Binomial peak bound. -/
theorem binomPeak_le_two_div_sqrt (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomPeak n p ≤ 2 / Real.sqrt ((n : ℝ) * p * (1 - p) + 1) := by
  have hrad_pos : 0 < (n : ℝ) * p * (1 - p) + 1 := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hp0 h1p)]
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * p * (1 - p) + 1) := Real.sqrt_pos.mpr hrad_pos
  refine (maxOnRange_le_iff (binomPMF n p) _ n).mpr fun j hj => ?_
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : (binomPMF n p j * Real.sqrt ((n : ℝ) * p * (1 - p) + 1)) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
    have hvar := binomPMF_sq_mul_var_le n hp0 hp1 hj
    have hle1 := binomPMF_le_one (n := n) hp0 hp1 j
    have hnn := binomPMF_nonneg n hp0 hp1 j
    have hsq1 : (binomPMF n p j) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hnn_lhs : 0 ≤ binomPMF n p j * Real.sqrt ((n : ℝ) * p * (1 - p) + 1) :=
    mul_nonneg (binomPMF_nonneg n hp0 hp1 j) (le_of_lt hsqrt_pos)
  nlinarith

/-! ### 3. Unimodality, Discrete Russo–Abel Identity & `Min-Budget` / AoN Barriers -/

/-- Exact 1-step adjacent difference for Binomial PMFs (`j < n`). -/
private lemma binomPMF_succ_sub (n : ℕ) (p : ℝ) {j : ℕ} (hj : j < n) :
    ((j + 1 : ℕ) : ℝ) * (binomPMF n p (j + 1) - binomPMF n p j) =
      (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) *
        (((n + 1 : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ)) := by
  have hch_nat : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hj)
    have h2 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hj)
    have hf1 : Nat.factorial (j + 1) = (j + 1) * Nat.factorial j := Nat.factorial_succ j
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    have hf2 : Nat.factorial (n - j) = (n - j) * Nat.factorial (n - (j + 1)) := by
      conv_lhs => rw [hsub]
      rw [Nat.factorial_succ, ← hsub]
    have hpos : 0 < Nat.factorial j * Nat.factorial (n - (j + 1)) :=
      mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - (j + 1)))
    have heq : ((j + 1) * Nat.choose n (j + 1)) * (Nat.factorial j * Nat.factorial (n - (j + 1))) =
        ((n - j) * Nat.choose n j) * (Nat.factorial j * Nat.factorial (n - (j + 1))) := by
      have hL : Nat.choose n (j + 1) * (Nat.factorial (j + 1) * Nat.factorial (n - (j + 1))) =
          ((j + 1) * Nat.choose n (j + 1)) * (Nat.factorial j * Nat.factorial (n - (j + 1))) := by
        rw [hf1]; ring
      have hR : Nat.choose n j * (Nat.factorial j * Nat.factorial (n - j)) =
          ((n - j) * Nat.choose n j) * (Nat.factorial j * Nat.factorial (n - (j + 1))) := by
        rw [hf2]; ring
      linarith
    exact Nat.mul_right_cancel hpos heq
  have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
      ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hch_nat
  have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hj)
  have hp1 : (1 - p) ^ (n - j) = (1 - p) ^ (n - 1 - j) * (1 - p) := by
    have : n - j = (n - 1 - j) + 1 := by omega
    rw [this, pow_succ]
  have hp2 : n - (j + 1) = n - 1 - j := by omega
  unfold binomPMF
  rw [hp1, hp2, pow_succ]
  have hT : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - 1 - j)) =
      ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) * p ^ j * p * (1 - p) ^ (n - 1 - j) := by
    calc
      _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ)) * p ^ j * p * (1 - p) ^ (n - 1 - j) := by ring
      _ = ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) * p ^ j * p * (1 - p) ^ (n - 1 - j) := by rw [hch]
  rw [mul_sub, hT, hnj]
  push_cast
  ring

/-- Binomial unimodality for all `n : ℕ` and `p ∈ [0, 1]`. -/
lemma binomPMF_unimodal (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ mStar ≤ n,
      (∀ j < mStar, binomPMF n p j ≤ binomPMF n p (j + 1)) ∧
      (∀ j, mStar ≤ j → j < n → binomPMF n p (j + 1) ≤ binomPMF n p j) := by
  let mStar : ℕ := min n (Nat.floor (((n + 1 : ℕ) : ℝ) * p))
  refine ⟨mStar, min_le_left _ _, ?_, ?_⟩
  · intro j hj
    have hjn : j < n := lt_of_lt_of_le hj (min_le_left _ _)
    have hjf : j + 1 ≤ Nat.floor (((n + 1 : ℕ) : ℝ) * p) :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hj (min_le_right _ _))
    have hle : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p :=
      (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) hp0)).mp hjf
    have hdiff := binomPMF_succ_sub n p hjn
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) := by
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    have hrhs : 0 ≤ ((j + 1 : ℕ) : ℝ) * (binomPMF n p (j + 1) - binomPMF n p j) := by
      rw [hdiff]; exact mul_nonneg hnn (sub_nonneg.mpr hle)
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    nlinarith
  · intro j hmj hjn
    have hm_lt : mStar < n := lt_of_le_of_lt hmj hjn
    have hm_eq : mStar = Nat.floor (((n + 1 : ℕ) : ℝ) * p) := by
      simp only [mStar] at hm_lt ⊢
      exact min_eq_right (by omega)
    have hfl_lt : Nat.floor (((n + 1 : ℕ) : ℝ) * p) < j + 1 := by omega
    have hlt : ((n + 1 : ℕ) : ℝ) * p < ((j + 1 : ℕ) : ℝ) := Nat.lt_of_floor_lt hfl_lt
    have hdiff := binomPMF_succ_sub n p hjn
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) := by
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    have hrhs : ((j + 1 : ℕ) : ℝ) * (binomPMF n p (j + 1) - binomPMF n p j) ≤ 0 := by
      rw [hdiff]; exact mul_nonpos_of_nonneg_of_nonpos hnn (by linarith)
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    nlinarith

private lemma sum_Ico_sub_succ (b : ℕ → ℝ) :
    ∀ {a c : ℕ}, a ≤ c → ∑ j ∈ Finset.Ico a c, (b j - b (j + 1)) = b a - b c := by
  intro a c hac
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
      rw [Finset.sum_Ico_succ_top ham, ih]
      ring

/-- Abel summation-by-parts bound for unimodal weights `b` and arbitrary `[0, B]`-bounded `t`
    (zero monotonicity assumption on `t`!). -/
private lemma abel_unimodal_bound (n : ℕ) (b t : ℕ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hb_nn : ∀ j ≤ n, 0 ≤ b j)
    (ht : ∀ j ≤ n + 1, 0 ≤ t j ∧ t j ≤ B)
    {mStar : ℕ} (hm : mStar ≤ n)
    (hinc : ∀ j < mStar, b j ≤ b (j + 1))
    (hdec : ∀ j, mStar ≤ j → j < n → b (j + 1) ≤ b j) :
    ∑ j ∈ Finset.range (n + 1), b j * (t (j + 1) - t j) ≤ B * b mStar := by
  have hab :
      ∑ j ∈ Finset.range (n + 1), b j * (t (j + 1) - t j) =
      b n * t (n + 1) - b 0 * t 0 + ∑ j ∈ Finset.range n, (b j - b (j + 1)) * t (j + 1) := by
    have h1 : ∑ j ∈ Finset.range (n + 1), b j * (t (j + 1) - t j) =
        (∑ j ∈ Finset.range (n + 1), b j * t (j + 1)) - ∑ j ∈ Finset.range (n + 1), b j * t j := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    rw [h1, Finset.sum_range_succ (fun j => b j * t (j + 1)) n,
        Finset.sum_range_succ' (fun j => b j * t j) n]
    have hsub :
        ∑ j ∈ Finset.range n, b j * t (j + 1) - ∑ j ∈ Finset.range n, b (j + 1) * t (j + 1) =
        ∑ j ∈ Finset.range n, (b j - b (j + 1)) * t (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hab]
  have hsplit : Finset.range n = Finset.range mStar ∪ Finset.Ico mStar n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range mStar) (Finset.Ico mStar n) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : ∑ j ∈ Finset.range mStar, (b j - b (j + 1)) * t (j + 1) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => ?_
    have hjm : j < mStar := Finset.mem_range.mp hj
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hinc j hjm))
      (ht (j + 1) (by omega)).1
  have hpart2 : ∑ j ∈ Finset.Ico mStar n, (b j - b (j + 1)) * t (j + 1) ≤ (b mStar - b n) * B := by
    calc
      ∑ j ∈ Finset.Ico mStar n, (b j - b (j + 1)) * t (j + 1)
          ≤ ∑ j ∈ Finset.Ico mStar n, (b j - b (j + 1)) * B :=
            Finset.sum_le_sum fun j hj => by
              have hlo := (Finset.mem_Ico.mp hj).1
              have hhi := (Finset.mem_Ico.mp hj).2
              exact mul_le_mul_of_nonneg_left (ht (j + 1) (by omega)).2
                (sub_nonneg.mpr (hdec j hlo hhi))
      _ = (∑ j ∈ Finset.Ico mStar n, (b j - b (j + 1))) * B := (Finset.sum_mul _ _ _).symm
      _ = (b mStar - b n) * B := by rw [sum_Ico_sub_succ b hm]
  have htop : b n * t (n + 1) ≤ b n * B :=
    mul_le_mul_of_nonneg_left (ht (n + 1) (le_refl _)).2 (hb_nn n (le_refl _))
  have hbot : 0 ≤ b 0 * t 0 := mul_nonneg (hb_nn 0 (Nat.zero_le n)) (ht 0 (Nat.zero_le _)).1
  nlinarith

/-- Average transfer of `t` over all cardinality-`j` subsets of `A`. -/
noncomputable def avgTransfer {m : ℕ} (A : Finset (Fin m)) (t : Finset (Fin m) → ℝ) (j : ℕ) : ℝ :=
  (∑ Y ∈ A.powersetCard j, t Y) / (Nat.choose A.card j : ℝ)

private lemma avgTransfer_bounds {m : ℕ} (A : Finset (Fin m)) (t : Finset (Fin m) → ℝ)
    (B : ℝ) (ht : ∀ Y ∈ A.powerset, 0 ≤ t Y ∧ t Y ≤ B) {j : ℕ} (hj : j ≤ A.card) :
    0 ≤ avgTransfer A t j ∧ avgTransfer A t j ≤ B := by
  have hch_pos : (0 : ℝ) < (Nat.choose A.card j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hcard : (A.powersetCard j).card = Nat.choose A.card j := Finset.card_powersetCard j A
  unfold avgTransfer
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun Y hY => ?_) (le_of_lt hch_pos)
    exact (ht Y (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hY).1)).1
  · refine (div_le_iff₀ hch_pos).mpr ?_
    calc
      ∑ Y ∈ A.powersetCard j, t Y
          ≤ ∑ _Y ∈ A.powersetCard j, B :=
            Finset.sum_le_sum fun Y hY =>
              (ht Y (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hY).1)).2
      _ = (Nat.choose A.card j : ℝ) * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = B * (Nat.choose A.card j : ℝ) := mul_comm _ _

private lemma sum_powerset_by_card {m : ℕ} (A : Finset (Fin m)) (f : Finset (Fin m) → ℝ) :
    ∑ Y ∈ A.powerset, f Y =
      ∑ j ∈ Finset.range (A.card + 1), ∑ Y ∈ A.powersetCard j, f Y := by
  classical
  have hbi : A.powerset = (Finset.range (A.card + 1)).biUnion (fun j => A.powersetCard j) := by
    ext Y
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hY
      exact ⟨Y.card, Nat.lt_succ_of_le (Finset.card_le_card hY), hY, rfl⟩
    · rintro ⟨_, _, hY, _⟩; exact hY
  rw [hbi, Finset.sum_biUnion]
  intro j₁ _ j₂ _ hne
  change Disjoint (A.powersetCard j₁) (A.powersetCard j₂)
  rw [Finset.disjoint_left]
  intro Y hY1 hY2
  exact hne ((Finset.mem_powersetCard.mp hY1).2.symm.trans (Finset.mem_powersetCard.mp hY2).2)

private lemma obsProb_identical_const {m : ℕ} (P : IdenticalParams) (S A Y : Finset (Fin m))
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

private lemma obsProb_identical_erase_diff {m : ℕ} (P : IdenticalParams)
    (A Y : Finset (Fin m)) (hYA : Y ⊆ A) {i : Fin m} (hiA : i ∈ A) :
    (P.toMultitask m).obsProb Finset.univ A Y -
      (P.toMultitask m).obsProb (Finset.univ.erase i) A Y =
      if i ∈ Y then
        (P.p - P.q) * (P.p ^ (Y.card - 1) * (1 - P.p) ^ (A.card - Y.card))
      else
        -(P.p - P.q) * (P.p ^ Y.card * (1 - P.p) ^ (A.card - 1 - Y.card)) := by
  classical
  have hA : A = insert i (A.erase i) := (Finset.insert_erase hiA).symm
  have hni : i ∉ A.erase i := Finset.notMem_erase i A
  have hprod_rest :
      ∏ j ∈ A.erase i, (if j ∈ Y then (P.toMultitask m).succProb (Finset.univ.erase i) j
        else 1 - (P.toMultitask m).succProb (Finset.univ.erase i) j) =
      ∏ j ∈ A.erase i, (if j ∈ Y then P.p else 1 - P.p) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [IdenticalParams.toMultitask, MultitaskInstance.succProb, hji]
  have hprod_rest_u :
      ∏ j ∈ A.erase i, (if j ∈ Y then (P.toMultitask m).succProb Finset.univ j
        else 1 - (P.toMultitask m).succProb Finset.univ j) =
      ∏ j ∈ A.erase i, (if j ∈ Y then P.p else 1 - P.p) := by
    refine Finset.prod_congr rfl fun j _ => by
      simp [IdenticalParams.toMultitask, MultitaskInstance.succProb]
  have hrest_val :
      ∏ j ∈ A.erase i, (if j ∈ Y then P.p else 1 - P.p) =
      P.p ^ (Y.erase i).card * (1 - P.p) ^ ((A.erase i).card - (Y.erase i).card) := by
    have hsub : Y.erase i ⊆ A.erase i := Finset.erase_subset_erase i hYA
    have h := obsProb_identical_const P Finset.univ (A.erase i) (Y.erase i) hsub P.p
      (fun j _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb])
    rw [← h]
    unfold MultitaskInstance.obsProb
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [IdenticalParams.toMultitask, MultitaskInstance.succProb, hji]
  unfold MultitaskInstance.obsProb
  conv_lhs => rw [hA, Finset.prod_insert hni, Finset.prod_insert hni]
  rw [hprod_rest_u, hprod_rest, hrest_val]
  by_cases hiY : i ∈ Y
  · simp only [hiY, ↓reduceIte, IdenticalParams.toMultitask, MultitaskInstance.succProb,
      Finset.mem_univ, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
    rw [Finset.card_erase_of_mem hiY, Finset.card_erase_of_mem hiA]
    have hsub : A.card - 1 - (Y.card - 1) = A.card - Y.card := by
      have h1 : 1 ≤ Y.card := Finset.card_pos.mpr ⟨i, hiY⟩
      have h2 : Y.card ≤ A.card := Finset.card_le_card hYA
      omega
    rw [hsub]
    ring
  · simp only [hiY, ↓reduceIte, IdenticalParams.toMultitask, MultitaskInstance.succProb,
      Finset.mem_univ, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
    rw [Finset.erase_eq_of_notMem hiY, Finset.card_erase_of_mem hiA]
    ring

/-- **Exact Discrete Russo–Abel Identity** for identical tasks on any nonempty audited set `A`. -/
lemma discrete_russo_abel_subset {m : ℕ} (P : IdenticalParams) (A : Finset (Fin m))
    (hApos : 1 ≤ A.card) (t : Finset (Fin m) → ℝ) :
    ∑ i ∈ A, ∑ Y ∈ A.powerset,
        ((P.toMultitask m).obsProb Finset.univ A Y -
          (P.toMultitask m).obsProb (Finset.univ.erase i) A Y) * t Y =
      (A.card : ℝ) * (P.p - P.q) *
        ∑ j ∈ Finset.range A.card,
          binomPMF (A.card - 1) P.p j * (avgTransfer A t (j + 1) - avgTransfer A t j) := by
  classical
  rw [Finset.sum_comm]
  have hinner : ∀ Y ∈ A.powerset,
      ∑ i ∈ A, ((P.toMultitask m).obsProb Finset.univ A Y -
          (P.toMultitask m).obsProb (Finset.univ.erase i) A Y) * t Y =
      (P.p - P.q) * t Y *
        ((Y.card : ℝ) * P.p ^ (Y.card - 1) * (1 - P.p) ^ (A.card - Y.card) -
         ((A.card - Y.card : ℕ) : ℝ) * P.p ^ Y.card * (1 - P.p) ^ (A.card - 1 - Y.card)) := by
    intro Y hY
    have hYA : Y ⊆ A := Finset.mem_powerset.mp hY
    have hrew : ∀ i ∈ A,
        ((P.toMultitask m).obsProb Finset.univ A Y -
          (P.toMultitask m).obsProb (Finset.univ.erase i) A Y) * t Y =
        if i ∈ Y then
          (P.p - P.q) * t Y * (P.p ^ (Y.card - 1) * (1 - P.p) ^ (A.card - Y.card))
        else
          -(P.p - P.q) * t Y * (P.p ^ Y.card * (1 - P.p) ^ (A.card - 1 - Y.card)) := by
      intro i hiA
      rw [obsProb_identical_erase_diff P A Y hYA hiA]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite]
    have hf1 : A.filter (fun i => i ∈ Y) = Y := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hx => ⟨hYA hx, hx⟩⟩
    have hf2 : A.filter (fun i => i ∉ Y) = A \ Y := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
    rw [hf1, hf2, Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hYA,
        nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hinner, sum_powerset_by_card]
  have hbycard : ∀ j ∈ Finset.range (A.card + 1),
      ∑ Y ∈ A.powersetCard j,
        (P.p - P.q) * t Y *
          ((Y.card : ℝ) * P.p ^ (Y.card - 1) * (1 - P.p) ^ (A.card - Y.card) -
           ((A.card - Y.card : ℕ) : ℝ) * P.p ^ Y.card * (1 - P.p) ^ (A.card - 1 - Y.card)) =
      (A.card : ℝ) * (P.p - P.q) *
        ((if 1 ≤ j then binomPMF (A.card - 1) P.p (j - 1) * avgTransfer A t j else 0) -
         (if j < A.card then binomPMF (A.card - 1) P.p j * avgTransfer A t j else 0)) := by
    intro j hj
    have hjle : j ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch_ne : (Nat.choose A.card j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hjle))
    have hsum_t : ∑ Y ∈ A.powersetCard j, t Y = (Nat.choose A.card j : ℝ) * avgTransfer A t j := by
      unfold avgTransfer; exact (mul_div_cancel₀ _ hch_ne).symm
    have hpull :
        ∑ Y ∈ A.powersetCard j,
          (P.p - P.q) * t Y *
            ((Y.card : ℝ) * P.p ^ (Y.card - 1) * (1 - P.p) ^ (A.card - Y.card) -
             ((A.card - Y.card : ℕ) : ℝ) * P.p ^ Y.card * (1 - P.p) ^ (A.card - 1 - Y.card)) =
        (P.p - P.q) *
          ((j : ℝ) * P.p ^ (j - 1) * (1 - P.p) ^ (A.card - j) -
           ((A.card - j : ℕ) : ℝ) * P.p ^ j * (1 - P.p) ^ (A.card - 1 - j)) *
          ∑ Y ∈ A.powersetCard j, t Y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y hY => ?_
      rw [(Finset.mem_powersetCard.mp hY).2]
      ring
    rw [hpull, hsum_t]
    have hT1 : (j : ℝ) * (Nat.choose A.card j : ℝ) * P.p ^ (j - 1) * (1 - P.p) ^ (A.card - j) =
        (A.card : ℝ) * if 1 ≤ j then binomPMF (A.card - 1) P.p (j - 1) else 0 := by
      by_cases hj1 : 1 ≤ j
      · simp only [hj1, ↓reduceIte]
        have hch_nat : j * Nat.choose A.card j = A.card * Nat.choose (A.card - 1) (j - 1) := by
          have h := Nat.add_one_mul_choose_eq (A.card - 1) (j - 1)
          have h1 : A.card - 1 + 1 = A.card := by omega
          have h2 : j - 1 + 1 = j := by omega
          rw [h1, h2] at h; linarith
        have hch : (j : ℝ) * (Nat.choose A.card j : ℝ) =
            (A.card : ℝ) * (Nat.choose (A.card - 1) (j - 1) : ℝ) := by exact_mod_cast hch_nat
        have hexp : A.card - 1 - (j - 1) = A.card - j := by omega
        unfold binomPMF
        rw [hexp, hch]; ring
      · have hj0 : j = 0 := by omega
        subst hj0; simp
    have hT2 : ((A.card - j : ℕ) : ℝ) * (Nat.choose A.card j : ℝ) *
        P.p ^ j * (1 - P.p) ^ (A.card - 1 - j) =
        (A.card : ℝ) * if j < A.card then binomPMF (A.card - 1) P.p j else 0 := by
      by_cases hjl : j < A.card
      · simp only [hjl, ↓reduceIte]
        have hch_nat : (A.card - j) * Nat.choose A.card j = A.card * Nat.choose (A.card - 1) j := by
          have h := Nat.add_one_mul_choose_eq (A.card - 1) (A.card - 1 - j)
          have h1 : A.card - 1 + 1 = A.card := by omega
          have h2 : A.card - 1 - j + 1 = A.card - j := by omega
          rw [h1, h2] at h
          have hs1 : Nat.choose A.card (A.card - j) = Nat.choose A.card j := Nat.choose_symm hjle
          have hs2 : Nat.choose (A.card - 1) (A.card - 1 - j) = Nat.choose (A.card - 1) j :=
            Nat.choose_symm (by omega)
          rw [hs1, hs2] at h; linarith
        have hch : ((A.card - j : ℕ) : ℝ) * (Nat.choose A.card j : ℝ) =
            (A.card : ℝ) * (Nat.choose (A.card - 1) j : ℝ) := by exact_mod_cast hch_nat
        unfold binomPMF
        rw [hch]; ring
      · have hjA : j = A.card := by omega
        subst hjA; simp
    have hcomb :
        (P.p - P.q) *
          ((j : ℝ) * P.p ^ (j - 1) * (1 - P.p) ^ (A.card - j) -
           ((A.card - j : ℕ) : ℝ) * P.p ^ j * (1 - P.p) ^ (A.card - 1 - j)) *
          ((Nat.choose A.card j : ℝ) * avgTransfer A t j) =
        (P.p - P.q) * avgTransfer A t j *
          ((j : ℝ) * (Nat.choose A.card j : ℝ) * P.p ^ (j - 1) * (1 - P.p) ^ (A.card - j) -
           ((A.card - j : ℕ) : ℝ) * (Nat.choose A.card j : ℝ) * P.p ^ j * (1 - P.p) ^ (A.card - 1 - j)) := by
      ring
    rw [hcomb, hT1, hT2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hbycard, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have hS1 :
      ∑ j ∈ Finset.range (A.card + 1),
        (if 1 ≤ j then binomPMF (A.card - 1) P.p (j - 1) * avgTransfer A t j else 0) =
      ∑ j ∈ Finset.range A.card, binomPMF (A.card - 1) P.p j * avgTransfer A t (j + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hS2 :
      ∑ j ∈ Finset.range (A.card + 1),
        (if j < A.card then binomPMF (A.card - 1) P.p j * avgTransfer A t j else 0) =
      ∑ j ∈ Finset.range A.card, binomPMF (A.card - 1) P.p j * avgTransfer A t j := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
  rw [hS1, hS2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Main Theorem (2b) Part 2:** Russo–Abel & TV `Min-Budget` barrier over `|A| ≤ k`
    (without assuming monotonicity of `t`). -/
theorem russo_abel_minBudget_barrier {m k : ℕ} {P : IdenticalParams} {B : ℝ}
    {C : NonAdaptiveContract m}
    (hP : P.Valid) (hk1 : 1 ≤ k) (_hkm : k ≤ m) (_hp1 : P.p < 1)
    (hCv : C.Valid (uniformAuditFamily m k)) (hCb : C.BoundedBy (uniformAuditFamily m k) B)
    (hCic : C.ImplementsFullEffort (P.toMultitask m)) :
    0 < binomPeak (k - 1) P.p ∧
    0 < binomTV k P.p P.q ∧
    (m : ℝ) * P.c / ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p) ≤ B ∧
    (m : ℝ) * P.c / binomTV k P.p P.q ≤ B := by
  classical
  have hp0 : 0 ≤ P.p := le_of_lt (lt_of_le_of_lt hP.2.1 hP.2.2.1)
  have hp1_le : P.p ≤ 1 := hP.2.2.2
  have hpq_pos : 0 < P.p - P.q := sub_pos.mpr hP.2.2.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hpeak_pos : 0 < binomPeak (k - 1) P.p := binomPeak_pos (k - 1) hp0 hp1_le
  have htv_pos : 0 < binomTV k P.p P.q := binomTV_pos hk1 hP.2.1 hP.2.2.1
  have hB_nn : 0 ≤ B := by
    have h0 := hCv.2.2.2 ∅ (by simp [uniformAuditFamily]) ∅ (Finset.empty_mem_powerset _)
    have h1 := hCb ∅ (by simp [uniformAuditFamily]) ∅ (Finset.empty_mem_powerset _)
    linarith
  refine ⟨hpeak_pos, htv_pos, ?_, ?_⟩
  · -- Russo–Abel bound via sum of all `m` single-shirk IC constraints
    have hsum_ic : (m : ℝ) * P.c ≤
        ∑ i : Fin m, (C.expectedPay (P.toMultitask m) Finset.univ -
          C.expectedPay (P.toMultitask m) (Finset.univ.erase i)) := by
      have hshirk : ∀ i : Fin m, (P.toMultitask m).shirkCost (Finset.univ.erase i) = P.c := fun i => by
        unfold MultitaskInstance.shirkCost
        have hs : Finset.univ \ Finset.univ.erase i = {i} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            Finset.mem_singleton, true_and, not_and]; tauto
        rw [hs, Finset.sum_singleton]; rfl
      calc
        (m : ℝ) * P.c = ∑ _i : Fin m, P.c := by simp
        _ ≤ ∑ i : Fin m, (C.expectedPay (P.toMultitask m) Finset.univ -
              C.expectedPay (P.toMultitask m) (Finset.univ.erase i)) :=
            Finset.sum_le_sum fun i _ => by rw [← hshirk i]; exact hCic (Finset.univ.erase i)
    have hrhs_eq :
        ∑ i : Fin m, (C.expectedPay (P.toMultitask m) Finset.univ -
          C.expectedPay (P.toMultitask m) (Finset.univ.erase i)) =
        ∑ A ∈ uniformAuditFamily m k, C.μ A *
          ∑ i ∈ A, ∑ Y ∈ A.powerset,
            ((P.toMultitask m).obsProb Finset.univ A Y -
              (P.toMultitask m).obsProb (Finset.univ.erase i) A Y) * C.t A Y := by
      have hrew : ∀ i : Fin m,
          C.expectedPay (P.toMultitask m) Finset.univ -
            C.expectedPay (P.toMultitask m) (Finset.univ.erase i) =
          ∑ A ∈ uniformAuditFamily m k, C.μ A *
            ∑ Y ∈ A.powerset,
              ((P.toMultitask m).obsProb Finset.univ A Y -
                (P.toMultitask m).obsProb (Finset.univ.erase i) A Y) * C.t A Y := by
        intro i
        rw [nonAdaptive_expectedPay_eq_sum_F _ Finset.univ hCv,
            nonAdaptive_expectedPay_eq_sum_F _ (Finset.univ.erase i) hCv,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun Y _ => by ring
      rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA => ?_
      refine Finset.sum_eq_zero fun Y _ => ?_
      have heq : (P.toMultitask m).obsProb (Finset.univ.erase i) A Y =
          (P.toMultitask m).obsProb Finset.univ A Y := by
        unfold MultitaskInstance.obsProb
        refine Finset.prod_congr rfl fun j hjA => ?_
        have hji : j ≠ i := fun h => hiA (h ▸ hjA)
        simp [MultitaskInstance.succProb, hji]
      rw [heq, sub_self, zero_mul]
    rw [hrhs_eq] at hsum_ic
    have hub :
        ∑ A ∈ uniformAuditFamily m k, C.μ A *
          ∑ i ∈ A, ∑ Y ∈ A.powerset,
            ((P.toMultitask m).obsProb Finset.univ A Y -
              (P.toMultitask m).obsProb (Finset.univ.erase i) A Y) * C.t A Y ≤
        B * ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p) := by
      calc
        _ ≤ ∑ A ∈ uniformAuditFamily m k,
              C.μ A * (B * ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p)) := by
            refine Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (hCv.1 A)
            have hcard_le : A.card ≤ k := (Finset.mem_filter.mp hA).2
            by_cases hA0 : A.card = 0
            · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
              subst hAe; simp only [Finset.sum_empty]; positivity
            · have hA1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
              rw [discrete_russo_abel_subset P A hA1 (C.t A)]
              rcases binomPMF_unimodal (A.card - 1) hp0 hp1_le with ⟨mStar, hm, hinc, hdec⟩
              have hrange : A.card = (A.card - 1) + 1 := by omega
              have habel := abel_unimodal_bound (A.card - 1) (binomPMF (A.card - 1) P.p)
                (avgTransfer A (C.t A)) B hB_nn
                (fun j _ => binomPMF_nonneg (A.card - 1) hp0 hp1_le j)
                (fun j hj => avgTransfer_bounds A (C.t A) B
                  (fun Y hY => ⟨hCv.2.2.2 A hA Y hY, hCb A hA Y hY⟩) (by omega))
                hm hinc hdec
              rw [← hrange] at habel
              have hmode : binomPMF (A.card - 1) P.p mStar ≤ binomPeak (A.card - 1) P.p :=
                binomPMF_le_binomPeak hp0 hp1_le mStar
              have hmed : (A.card : ℝ) * binomPeak (A.card - 1) P.p ≤
                  (k : ℝ) * binomPeak (k - 1) P.p :=
                binomPeak_mediant_mono hA1 hcard_le hp0 hp1_le
              have hstep1 :
                  (A.card : ℝ) * (P.p - P.q) *
                    ∑ j ∈ Finset.range A.card,
                      binomPMF (A.card - 1) P.p j *
                        (avgTransfer A (C.t A) (j + 1) - avgTransfer A (C.t A) j) ≤
                  (A.card : ℝ) * (P.p - P.q) * (B * binomPeak (A.card - 1) P.p) := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hpq_pos))
                exact le_trans habel (mul_le_mul_of_nonneg_left hmode hB_nn)
              have hstep2 :
                  (A.card : ℝ) * (P.p - P.q) * (B * binomPeak (A.card - 1) P.p) ≤
                  B * ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p) := by
                have hbpq : 0 ≤ B * (P.p - P.q) := mul_nonneg hB_nn (le_of_lt hpq_pos)
                have hmul := mul_le_mul_of_nonneg_left hmed hbpq
                linarith
              exact le_trans hstep1 hstep2
        _ = (∑ A ∈ uniformAuditFamily m k, C.μ A) *
              (B * ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p)) := (Finset.sum_mul _ _ _).symm
        _ = B * ((k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p) := by rw [hCv.2.2.1, one_mul]
    have hden_pos : 0 < (k : ℝ) * (P.p - P.q) * binomPeak (k - 1) P.p := by positivity
    exact (div_le_iff₀ hden_pos).mpr (le_trans hsum_ic hub)
  · -- TV bound via full-shirk IC constraint (`S = ∅`)
    have hic0 := hCic ∅
    have hshirk0 : (P.toMultitask m).shirkCost ∅ = (m : ℝ) * P.c := by
      simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
    rw [hshirk0, nonAdaptive_expectedPay_eq_sum_F _ Finset.univ hCv,
        nonAdaptive_expectedPay_eq_sum_F _ ∅ hCv, ← Finset.sum_sub_distrib] at hic0
    have hub :
        ∑ A ∈ uniformAuditFamily m k,
          (C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb Finset.univ A Y * C.t A Y -
           C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb ∅ A Y * C.t A Y) ≤
        B * binomTV k P.p P.q := by
      calc
        _ ≤ ∑ A ∈ uniformAuditFamily m k, C.μ A * (B * binomTV k P.p P.q) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hcard_le : A.card ≤ k := (Finset.mem_filter.mp hA).2
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            refine mul_le_mul_of_nonneg_left ?_ (hCv.1 A)
            have hrew :
                ∑ Y ∈ A.powerset,
                  ((P.toMultitask m).obsProb Finset.univ A Y * C.t A Y -
                   (P.toMultitask m).obsProb ∅ A Y * C.t A Y) =
                ∑ j ∈ Finset.range (A.card + 1),
                  (binomPMF A.card P.p j - binomPMF A.card P.q j) * avgTransfer A (C.t A) j := by
              rw [sum_powerset_by_card]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjle : j ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hch_ne : (Nat.choose A.card j : ℝ) ≠ 0 :=
                ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hjle))
              have hsum_t : ∑ Y ∈ A.powersetCard j, C.t A Y =
                  (Nat.choose A.card j : ℝ) * avgTransfer A (C.t A) j := by
                unfold avgTransfer; exact (mul_div_cancel₀ _ hch_ne).symm
              have hterm : ∀ Y ∈ A.powersetCard j,
                  (P.toMultitask m).obsProb Finset.univ A Y * C.t A Y -
                    (P.toMultitask m).obsProb ∅ A Y * C.t A Y =
                  (P.p ^ j * (1 - P.p) ^ (A.card - j) - P.q ^ j * (1 - P.q) ^ (A.card - j)) *
                    C.t A Y := by
                intro Y hY
                have hYA : Y ⊆ A := (Finset.mem_powersetCard.mp hY).1
                have hYc : Y.card = j := (Finset.mem_powersetCard.mp hY).2
                rw [obsProb_identical_const P Finset.univ A Y hYA P.p
                      (fun _ _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb]),
                    obsProb_identical_const P ∅ A Y hYA P.q
                      (fun _ _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb]),
                    hYc]
                ring
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_t]
              unfold binomPMF; ring
            rw [hrew]
            have hzero :
                ∑ j ∈ Finset.range (A.card + 1),
                  (binomPMF A.card P.p j - binomPMF A.card P.q j) * (B / 2) = 0 := by
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, binomPMF_sum_one, binomPMF_sum_one,
                  sub_self, zero_mul]
            have hshift :
                ∑ j ∈ Finset.range (A.card + 1),
                  (binomPMF A.card P.p j - binomPMF A.card P.q j) * avgTransfer A (C.t A) j =
                ∑ j ∈ Finset.range (A.card + 1),
                  (binomPMF A.card P.p j - binomPMF A.card P.q j) *
                    (avgTransfer A (C.t A) j - B / 2) := by
              have := congrArg (fun x => (∑ j ∈ Finset.range (A.card + 1),
                (binomPMF A.card P.p j - binomPMF A.card P.q j) * avgTransfer A (C.t A) j) - x) hzero
              rw [sub_zero, ← Finset.sum_sub_distrib] at this
              rw [← this]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hshift]
            have htv_r :
                ∑ j ∈ Finset.range (A.card + 1),
                  (binomPMF A.card P.p j - binomPMF A.card P.q j) *
                    (avgTransfer A (C.t A) j - B / 2) ≤
                B * binomTV A.card P.p P.q := by
              unfold binomTV
              have hle :
                  ∑ j ∈ Finset.range (A.card + 1),
                    (binomPMF A.card P.p j - binomPMF A.card P.q j) *
                      (avgTransfer A (C.t A) j - B / 2) ≤
                  ∑ j ∈ Finset.range (A.card + 1),
                    |binomPMF A.card P.p j - binomPMF A.card P.q j| * (B / 2) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjle : j ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hbd := avgTransfer_bounds A (C.t A) B
                  (fun Y hY => ⟨hCv.2.2.2 A hA Y hY, hCb A hA Y hY⟩) hjle
                have habs : |avgTransfer A (C.t A) j - B / 2| ≤ B / 2 :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                calc
                  (binomPMF A.card P.p j - binomPMF A.card P.q j) *
                      (avgTransfer A (C.t A) j - B / 2)
                      ≤ |(binomPMF A.card P.p j - binomPMF A.card P.q j) *
                          (avgTransfer A (C.t A) j - B / 2)| := le_abs_self _
                  _ = |binomPMF A.card P.p j - binomPMF A.card P.q j| *
                        |avgTransfer A (C.t A) j - B / 2| := abs_mul _ _
                  _ ≤ |binomPMF A.card P.p j - binomPMF A.card P.q j| * (B / 2) :=
                        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
              rw [← Finset.sum_mul] at hle
              linarith
            exact le_trans htv_r (mul_le_mul_of_nonneg_left (binomTV_mono hcard_le P.p P.q) hB_nn)
        _ = (∑ A ∈ uniformAuditFamily m k, C.μ A) * (B * binomTV k P.p P.q) :=
            (Finset.sum_mul _ _ _).symm
        _ = B * binomTV k P.p P.q := by rw [hCv.2.2.1, one_mul]
    exact (div_le_iff₀ htv_pos).mpr (le_trans hic0 hub)

/-- **Main Theorem (2b) Part 3:** Exact-`k` AoN exponential budget barrier `mc / (p^k - q^k) ≤ B`. -/
theorem exactK_aon_minBudget_barrier {m k : ℕ} {P : IdenticalParams} {B : ℝ}
    {C : NonAdaptiveContract m}
    (hP : P.Valid) (hk1 : 1 ≤ k) (_hkm : k ≤ m)
    (hCv : C.Valid (uniformAuditFamily m k)) (hCaon : C.IsAoN (uniformAuditFamily m k))
    (hcard : ∀ A ∈ uniformAuditFamily m k, C.μ A ≠ 0 → A.card = k)
    (hCb : C.BoundedBy (uniformAuditFamily m k) B)
    (hCic : C.ImplementsFullEffort (P.toMultitask m)) :
    (m : ℝ) * P.c / (P.p ^ k - P.q ^ k) ≤ B := by
  have hpkq_pos : 0 < P.p ^ k - P.q ^ k :=
    sub_pos.mpr (pow_lt_pow_left₀ hP.2.2.1 hP.2.1 (by omega))
  have hic0 := hCic ∅
  have hshirk0 : (P.toMultitask m).shirkCost ∅ = (m : ℝ) * P.c := by
    simp [MultitaskInstance.shirkCost, IdenticalParams.toMultitask]
  rw [hshirk0, nonAdaptive_expectedPay_eq_sum_F _ Finset.univ hCv,
      nonAdaptive_expectedPay_eq_sum_F _ ∅ hCv, ← Finset.sum_sub_distrib] at hic0
  have hub :
      ∑ A ∈ uniformAuditFamily m k,
        (C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb Finset.univ A Y * C.t A Y -
         C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb ∅ A Y * C.t A Y) ≤
      B * (P.p ^ k - P.q ^ k) := by
    calc
      _ ≤ ∑ A ∈ uniformAuditFamily m k, C.μ A * (B * (P.p ^ k - P.q ^ k)) := by
          refine Finset.sum_le_sum fun A hA => ?_
          by_cases hμ0 : C.μ A = 0
          · simp [hμ0]
          · have hAk : A.card = k := hcard A hA hμ0
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            refine mul_le_mul_of_nonneg_left ?_ (hCv.1 A)
            have hsingle :
                ∑ Y ∈ A.powerset,
                  ((P.toMultitask m).obsProb Finset.univ A Y * C.t A Y -
                   (P.toMultitask m).obsProb ∅ A Y * C.t A Y) =
                (P.p ^ k - P.q ^ k) * C.t A A := by
              rw [Finset.sum_eq_single A]
              · have h1 := obsProb_identical_const P Finset.univ A A (Finset.Subset.refl A) P.p
                  (fun _ _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb])
                have h2 := obsProb_identical_const P ∅ A A (Finset.Subset.refl A) P.q
                  (fun _ _ => by simp [IdenticalParams.toMultitask, MultitaskInstance.succProb])
                simp only [Nat.sub_self, pow_zero, mul_one, hAk] at h1 h2
                rw [h1, h2]; ring
              · intro Y hY hne
                rw [hCaon A hA Y hY hne]; ring
              · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl A)) h
            rw [hsingle]
            have htB : C.t A A ≤ B := hCb A hA A (Finset.mem_powerset.mpr (Finset.Subset.refl A))
            nlinarith
      _ = (∑ A ∈ uniformAuditFamily m k, C.μ A) * (B * (P.p ^ k - P.q ^ k)) :=
          (Finset.sum_mul _ _ _).symm
      _ = B * (P.p ^ k - P.q ^ k) := by rw [hCv.2.2.1, one_mul]
  exact (div_le_iff₀ hpkq_pos).mpr (le_trans hic0 hub)

end AuditedMultitask

end
