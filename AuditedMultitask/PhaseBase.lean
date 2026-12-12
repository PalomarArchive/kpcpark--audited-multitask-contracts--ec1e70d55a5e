module

public import AuditedMultitask.Statement
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 5: Separated Potential `Ψ_{k, s}` & Binomial Induction Base (Thm 2c Base)

Decoupled from Module 4 (`AuditedMultitask.Russo`), depending only on `AuditedMultitask.Statement`
and Mathlib. Proves the core high-reliability anti-bundling potential inequality:
- Separated potential `phasePotential k s x = (k x - F_k(x, s)) / (x (2 - x))` and its
  exact Pascal recursion.
- Direct algebraic proofs for `s = 0` and `s = k` for all `k ≥ 2`.
- Full lemma `∀ m ≥ 5, ∀ j < m, ∀ p ∈ [1/2, 1], (1 + p) b_{m, p}(j) ≤ p` via:
  (i) four degree-6 nonnegative polynomials at `m = 5, j ∈ {0, 1, 2, 3}`,
  (ii) exact analytic SOS proof for `j = m - 1` (`∀ m ≥ 5`, via `(1 + t)^m ≥ m^2 t^2`),
  (iii) Pascal convexity step for `j < m - 1`.
- Ten all-nonnegative barycentric base cases (`k ∈ {2, 3, 4, 5}, 1 ≤ s ≤ k - 1`) and
  induction establishing `phasePotential k s q ≤ phasePotential k s p` for all `k ≥ 2`,
  `0 ≤ s ≤ k`, `0 < q < p < 1`, `1 ≤ p + q`.
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Binomial Tail, Separated Potential `Ψ_{k, s}`, Pascal Recursion & Endpoints -/

/-- Upper Binomial tail `F_k(x, s) = ∑_{j = s}^k b_{k, x}(j)`. -/
def binomTail (k : ℕ) (x : ℝ) (s : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc s k, binomPMF k x j

/-- Separated anti-bundling potential `Ψ_{k, s}(x) = (k x - F_k(x, s)) / (x (2 - x))`. -/
noncomputable def phasePotential (k s : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) * x - binomTail k x s) / (x * (2 - x))

lemma binomTail_zero (k : ℕ) (x : ℝ) : binomTail k x 0 = 1 := by
  unfold binomTail
  have hset : Finset.Icc 0 k = Finset.range (k + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]; omega
  rw [hset]
  have h := add_pow x (1 - x) k
  have h1 : (x + (1 - x)) ^ k = 1 := by ring_nf
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomPMF
  ring

lemma binomTail_self (k : ℕ) (x : ℝ) : binomTail k x k = x ^ k := by
  unfold binomTail
  simp [binomPMF]

lemma binomTail_succ_add (k : ℕ) (x : ℝ) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    binomTail k x (s - 1) = binomPMF k x (s - 1) + binomTail k x s := by
  unfold binomTail
  have hsplit : Finset.Icc (s - 1) k = insert (s - 1) (Finset.Icc s k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : s - 1 ∉ Finset.Icc s k := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem]

lemma binomPMF_pascal_step (k j : ℕ) (x : ℝ) :
    binomPMF (k + 1) x (j + 1) = x * binomPMF k x j + (1 - x) * binomPMF k x (j + 1) := by
  unfold binomPMF
  rw [Nat.choose_succ_succ]
  push_cast
  by_cases hjk : j < k
  · have h2 : k - j = (k - (j + 1)) + 1 := by omega
    rw [pow_succ]
    conv_lhs => rw [h2, pow_succ]
    conv_rhs => arg 1; rw [h2, pow_succ]
    ring
  · by_cases hjeq : j = k
    · subst hjeq
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self, pow_zero, mul_one]
      rw [pow_succ]; ring
    · have hgt1 : k < j := by omega
      have hgt2 : k < j + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
      simp

/-- Exact Pascal recursion for the Binomial upper tail (`1 ≤ s ≤ k`). -/
lemma binomTail_pascal (k s : ℕ) (x : ℝ) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    binomTail (k + 1) x s = x * binomTail k x (s - 1) + (1 - x) * binomTail k x s := by
  unfold binomTail
  have hIcc1 : Finset.Icc s (k + 1) = (Finset.Icc (s - 1) k).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; omega
  rw [hIcc1, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  have hrew : ∀ i ∈ Finset.Icc (s - 1) k,
      binomPMF (k + 1) x (i + 1) = x * binomPMF k x i + (1 - x) * binomPMF k x (i + 1) :=
    fun i _ => binomPMF_pascal_step k i x
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  congr 1
  have hshift : ∑ i ∈ Finset.Icc (s - 1) k, binomPMF k x (i + 1) =
      ∑ j ∈ Finset.Icc s (k + 1), binomPMF k x j := by
    rw [hIcc1, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  rw [hshift]
  have hsplit : Finset.Icc s (k + 1) = insert (k + 1) (Finset.Icc s k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k + 1 ∉ Finset.Icc s k := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem]
  have h0 : binomPMF k x (k + 1) = 0 := by
    unfold binomPMF; rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
  rw [h0, zero_add]

/-- Exact Pascal recursion for `Ψ_{k, s}(x)`. -/
lemma phasePotential_pascal (k s : ℕ) {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    phasePotential (k + 1) s x =
      x * phasePotential k (s - 1) x + (1 - x) * phasePotential k s x + 1 / (2 - x) := by
  unfold phasePotential
  rw [binomTail_pascal k s x hs1 hsk]
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h2xne : 2 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx2)
  push_cast
  field_simp [hxne, h2xne]
  ring

/-- Exact step-difference identity driving the induction `k → k + 1`. -/
lemma phasePotential_step_diff (k s : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hq0 : 0 < q) (hq2 : q < 2)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    phasePotential (k + 1) s p - phasePotential (k + 1) s q =
      q * (phasePotential k (s - 1) p - phasePotential k (s - 1) q) +
      (1 - q) * (phasePotential k s p - phasePotential k s q) +
      (p - q) / (p * (2 - p) * (2 - q)) * (p - (2 - q) * binomPMF k p (s - 1)) := by
  rw [phasePotential_pascal k s hp0 hp2 hs1 hsk,
      phasePotential_pascal k s hq0 hq2 hs1 hsk]
  have hgap : phasePotential k (s - 1) p - phasePotential k s p =
      -binomPMF k p (s - 1) / (p * (2 - p)) := by
    unfold phasePotential
    rw [binomTail_succ_add k p hs1 hsk]
    have hpne : p ≠ 0 := ne_of_gt hp0
    have h2pne : 2 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp2)
    field_simp [hpne, h2pne]
    ring
  have hdecomp :
      (p * phasePotential k (s - 1) p + (1 - p) * phasePotential k s p + 1 / (2 - p)) -
      (q * phasePotential k (s - 1) q + (1 - q) * phasePotential k s q + 1 / (2 - q)) =
      q * (phasePotential k (s - 1) p - phasePotential k (s - 1) q) +
      (1 - q) * (phasePotential k s p - phasePotential k s q) +
      (p - q) * (phasePotential k (s - 1) p - phasePotential k s p) +
      (1 / (2 - p) - 1 / (2 - q)) := by ring
  rw [hdecomp, hgap]
  have hpne : p ≠ 0 := ne_of_gt hp0
  have h2pne : 2 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp2)
  have h2qne : 2 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq2)
  field_simp [hpne, h2pne, h2qne]
  ring

/-- Direct endpoint `s = 0`: `Ψ_{k, 0}(q) ≤ Ψ_{k, 0}(p)` for all `k : ℕ`, `0 < q < p < 1`. -/
lemma phasePotential_mono_zero (k : ℕ) {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    phasePotential k 0 q ≤ phasePotential k 0 p := by
  unfold phasePotential
  rw [binomTail_zero, binomTail_zero]
  have hdp : 0 < p * (2 - p) := by nlinarith
  have hdq : 0 < q * (2 - q) := by nlinarith
  rw [div_le_div_iff₀ hdq hdp]
  have hident :
      ((k : ℝ) * p - 1) * (q * (2 - q)) - ((k : ℝ) * q - 1) * (p * (2 - p)) =
      (p - q) * ((k : ℝ) * p * q + (2 - p - q)) := by ring
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpos : 0 ≤ (p - q) * ((k : ℝ) * p * q + (2 - p - q)) := by
    refine mul_nonneg (by linarith) ?_
    have hkpq : 0 ≤ (k : ℝ) * p * q := by positivity
    linarith
  linarith

private lemma pow_sub_pow_eq_sum (p q : ℝ) :
    ∀ n : ℕ, p ^ (n + 1) - q ^ (n + 1) = (p - q) * ∑ i ∈ Finset.range (n + 1), p ^ i * q ^ (n - i)
  | 0 => by simp
  | n + 1 => by
      have ih := pow_sub_pow_eq_sum p q n
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hterm : ∑ i ∈ Finset.range (n + 1), p ^ i * q ^ (n + 1 - i) =
          q * ∑ i ∈ Finset.range (n + 1), p ^ i * q ^ (n - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hterm, mul_add]
      have hmul : (p - q) * (q * ∑ i ∈ Finset.range (n + 1), p ^ i * q ^ (n - i)) =
          q * (p ^ (n + 1) - q ^ (n + 1)) := by rw [ih]; ring
      rw [hmul, pow_succ, pow_succ]
      ring

/-- Direct endpoint `s = k`: `Ψ_{k, k}(q) ≤ Ψ_{k, k}(p)` for all `k ≥ 2`, `0 < q < p < 1`. -/
lemma phasePotential_mono_self {k : ℕ} (hk : 2 ≤ k) {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    phasePotential k k q ≤ phasePotential k k p := by
  unfold phasePotential
  rw [binomTail_self, binomTail_self]
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h2p : 0 < 2 - p := by linarith
  have h2q : 0 < 2 - q := by linarith
  have hred : ∀ x : ℝ, 0 < x → x < 2 → ((k : ℝ) * x - x ^ k) / (x * (2 - x)) =
      ((k : ℝ) - x ^ (k - 1)) / (2 - x) := by
    intro x hx hx2
    have hkx : x ^ k = x * x ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    rw [hkx]
    have hxne : x ≠ 0 := ne_of_gt hx
    have h2xne : 2 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx2)
    field_simp [hxne, h2xne]
  rw [hred q hq0 (by linarith), hred p hp0 (by linarith), div_le_div_iff₀ h2q h2p]
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  cases r with
  | zero =>
      simp only [zero_add]
      push_cast
      nlinarith
  | succ r =>
      have hdiff :
          (((r + 1 + 2 : ℕ) : ℝ) - p ^ (r + 1 + 2 - 1)) * (2 - q) -
          (((r + 1 + 2 : ℕ) : ℝ) - q ^ (r + 1 + 2 - 1)) * (2 - p) =
          ((r + 3 : ℕ) : ℝ) * (p - q) -
            2 * (p ^ (r + 2) - q ^ (r + 2)) + p * q * (p ^ (r + 1) - q ^ (r + 1)) := by
        have hsub : r + 1 + 2 - 1 = r + 2 := by omega
        rw [hsub]
        have hpow : p * q * (p ^ (r + 1) - q ^ (r + 1)) = q * p ^ (r + 2) - p * q ^ (r + 2) := by
          rw [pow_succ p (r + 1), pow_succ q (r + 1)]; ring
        rw [hpow]
        push_cast
        ring
      have hmain : 0 ≤ ((r + 3 : ℕ) : ℝ) * (p - q) -
          2 * (p ^ (r + 2) - q ^ (r + 2)) + p * q * (p ^ (r + 1) - q ^ (r + 1)) := by
        rw [pow_sub_pow_eq_sum p q (r + 1), pow_sub_pow_eq_sum p q r]
        have hfactor :
            ((r + 3 : ℕ) : ℝ) * (p - q) -
              2 * ((p - q) * ∑ i ∈ Finset.range (r + 2), p ^ i * q ^ (r + 1 - i)) +
              p * q * ((p - q) * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i)) =
            (p - q) * (((r + 3 : ℕ) : ℝ) -
              (2 * ∑ i ∈ Finset.range (r + 2), p ^ i * q ^ (r + 1 - i) -
               p * q * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i))) := by ring
        rw [hfactor]
        refine mul_nonneg (by linarith) (sub_nonneg.mpr ?_)
        have hsum_A : ∑ i ∈ Finset.range (r + 2), p ^ i * q ^ (r + 1 - i) =
            q ^ (r + 1) + p * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) := by
          rw [Finset.sum_range_succ', Finset.mul_sum]
          simp only [pow_zero, Nat.sub_zero, one_mul, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsub : r + 1 - (i + 1) = r - i := by omega
          rw [hsub, pow_succ]; ring
        have hsum_B : ∑ i ∈ Finset.range (r + 2), p ^ i * q ^ (r + 1 - i) =
            p ^ (r + 1) + q * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) := by
          rw [Finset.sum_range_succ, Finset.mul_sum]
          simp only [Nat.sub_self, pow_zero, mul_one, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : r + 1 - i = (r - i) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have hcomb :
            2 * ∑ i ∈ Finset.range (r + 2), p ^ i * q ^ (r + 1 - i) -
              p * q * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) =
            p ^ (r + 1) + q ^ (r + 1) +
              (p + q - p * q) * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) := by
          linarith
        rw [hcomb]
        have hp_le : p ^ (r + 1) ≤ 1 := pow_le_one₀ (le_of_lt hp0) (le_of_lt hp1)
        have hq_le : q ^ (r + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (by linarith)
        have hpq_le : p + q - p * q ≤ 1 := by nlinarith
        have hpq_nn : 0 ≤ p + q - p * q := by nlinarith
        have hS_le : ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) ≤ ((r + 1 : ℕ) : ℝ) := by
          calc
            ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i)
                ≤ ∑ _i ∈ Finset.range (r + 1), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hpi : p ^ i ≤ 1 := pow_le_one₀ (le_of_lt hp0) (le_of_lt hp1)
                  have hqi : q ^ (r - i) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (by linarith)
                  have hqnn : 0 ≤ q ^ (r - i) := pow_nonneg (le_of_lt hq0) _
                  nlinarith
            _ = ((r + 1 : ℕ) : ℝ) := by simp
        have hS_nn : 0 ≤ ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (le_of_lt hp0) _)
            (pow_nonneg (le_of_lt hq0) _)
        have hprod_le : (p + q - p * q) * ∑ i ∈ Finset.range (r + 1), p ^ i * q ^ (r - i) ≤
            ((r + 1 : ℕ) : ℝ) := by
          calc
            _ ≤ 1 * ((r + 1 : ℕ) : ℝ) := mul_le_mul hpq_le hS_le hS_nn zero_le_one
            _ = ((r + 1 : ℕ) : ℝ) := one_mul _
        push_cast at hprod_le ⊢
        linarith
      linarith

/-! ### 2. Core Inductive Step Lemma: `(1 + p) * b_{m, p}(j) ≤ p` (`m ≥ 5, j < m, p ∈ [1/2, 1]`) -/

/-- Analytic SOS bound `m^2 t^2 ≤ (1 + t)^m` for all `m ≥ 5` and `t ≥ 0`. -/
private lemma sq_mul_sq_le_one_add_pow {m : ℕ} (hm : 5 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (m : ℝ) ^ 2 * t ^ 2 ≤ (1 + t) ^ m := by
  by_cases hm5 : m = 5
  · subst hm5
    have hid : 640 * ((1 + t) ^ 5 - (5 : ℝ) ^ 2 * t ^ 2) =
        160 * (2 - 3 * t) ^ 2 + t * ((80 * t - 69) ^ 2 + 359) + 3200 * t ^ 4 + 640 * t ^ 5 := by
      ring
    have hpos : 0 ≤ 160 * (2 - 3 * t) ^ 2 + t * ((80 * t - 69) ^ 2 + 359) +
        3200 * t ^ 4 + 640 * t ^ 5 := by positivity
    push_cast
    linarith
  · have hm6 : 6 ≤ m := by omega
    have hbin : (1 + t) ^ m = ∑ j ∈ Finset.range (m + 1), t ^ j * 1 ^ (m - j) * (Nat.choose m j : ℝ) := by
      rw [add_comm 1 t, add_pow t 1 m]
    have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.range (m + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    have hsum_lb :
        ∑ j ∈ ({1, 2, 3} : Finset ℕ), t ^ j * 1 ^ (m - j) * (Nat.choose m j : ℝ) ≤ (1 + t) ^ m := by
      rw [hbin]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
    have h123 :
        ∑ j ∈ ({1, 2, 3} : Finset ℕ), t ^ j * 1 ^ (m - j) * (Nat.choose m j : ℝ) =
        (Nat.choose m 1 : ℝ) * t + (Nat.choose m 2 : ℝ) * t ^ 2 + (Nat.choose m 3 : ℝ) * t ^ 3 := by
      have h1 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
      have h2 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      simp only [one_pow, mul_one]
      ring
    rw [h123] at hsum_lb
    have hc1 : (Nat.choose m 1 : ℝ) = (m : ℝ) := by simp
    have hc2 : (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have hnat : 2 * Nat.choose m 2 = m * (m - 1) := by
        have h1 := Nat.add_one_mul_choose_eq (m - 1) 1
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1, Nat.choose_one_right] at h1
        linarith
      have hreal : 2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) hnat
        push_cast at this
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at this
        linarith
      linarith
    have hc3 : (Nat.choose m 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
      have hnat : 6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
        have h1 := Nat.add_one_mul_choose_eq (m - 1) 2
        have h2 := Nat.add_one_mul_choose_eq (m - 2) 1
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m - 2 + 1 = m - 1 := by omega
        rw [hm1] at h1; rw [hm2] at h2
        simp only [Nat.choose_one_right] at h2
        have h3 : 3 * (2 * Nat.choose m 3) = 2 * (m * Nat.choose (m - 1) 2) := by linarith
        have h4 : 2 * Nat.choose (m - 1) 2 = (m - 1) * (m - 2) := by linarith
        nlinarith
      have hreal : 6 * (Nat.choose m 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) hnat
        push_cast at this
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)] at this
        push_cast at this
        linarith
      linarith
    rw [hc1, hc2, hc3] at hsum_lb
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm6_r : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
    have hden_pos : 0 < 24 * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by nlinarith
    have hsos :
        24 * ((m : ℝ) - 1) * ((m : ℝ) - 2) *
          (1 - ((m : ℝ) + 1) * t / 2 + ((m : ℝ) - 1) * ((m : ℝ) - 2) * t ^ 2 / 6) =
        (2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * t - 3 * ((m : ℝ) + 1)) ^ 2 +
          3 * (5 * (m : ℝ) * ((m : ℝ) - 6) + 13) := by ring
    have hquad_nn : 0 ≤ 1 - ((m : ℝ) + 1) * t / 2 + ((m : ℝ) - 1) * ((m : ℝ) - 2) * t ^ 2 / 6 := by
      have hrhs_nn : 0 ≤ (2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * t - 3 * ((m : ℝ) + 1)) ^ 2 +
          3 * (5 * (m : ℝ) * ((m : ℝ) - 6) + 13) := by nlinarith [sq_nonneg (2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) * t - 3 * ((m : ℝ) + 1))]
      nlinarith
    have hmt : 0 ≤ (m : ℝ) * t := mul_nonneg (le_of_lt hm_pos) ht
    have hmul := mul_nonneg hmt hquad_nn
    have hrew : (m : ℝ) * t * (1 - ((m : ℝ) + 1) * t / 2 + ((m : ℝ) - 1) * ((m : ℝ) - 2) * t ^ 2 / 6) =
        ((m : ℝ) * t + (m : ℝ) * ((m : ℝ) - 1) / 2 * t ^ 2 +
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * t ^ 3) - (m : ℝ) ^ 2 * t ^ 2 := by ring
    linarith

/-- Analytic endpoint `j = m - 1` for ALL `m ≥ 5` and `p ∈ [1/2, 1]`. -/
private lemma one_add_p_mul_binomPMF_pred_le {m : ℕ} (hm : 5 ≤ m)
    {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) :
    (1 + p) * binomPMF m p (m - 1) ≤ p := by
  have hp_pos : 0 < p := by linarith
  have hch : Nat.choose m (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m)]
    have hsub : m - (m - 1) = 1 := by omega
    rw [hsub, Nat.choose_one_right]
  have hexp : m - (m - 1) = 1 := by omega
  have hpmf : binomPMF m p (m - 1) = (m : ℝ) * p ^ (m - 1) * (1 - p) := by
    unfold binomPMF; rw [hch, hexp, pow_one]
  rw [hpmf]
  have hp_pow : p ^ (m - 1) = p * p ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [hp_pow]
  have hgoal_eq : (1 + p) * ((m : ℝ) * (p * p ^ (m - 2)) * (1 - p)) =
      p * ((m : ℝ) * p ^ (m - 2) * (1 - p ^ 2)) := by ring
  rw [hgoal_eq]
  suffices h1 : (m : ℝ) * p ^ (m - 2) * (1 - p ^ 2) ≤ 1 by nlinarith
  have hx_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have hx_le : p ^ 2 ≤ 1 := by nlinarith
  let t : ℝ := (1 - p ^ 2) / p ^ 2
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_le) (le_of_lt hx_pos)
  have h1pt : 1 + t = 1 / p ^ 2 := by
    simp only [t]; field_simp [ne_of_gt hx_pos]; ring
  have hbound := sq_mul_sq_le_one_add_pow hm ht_nn
  rw [h1pt, one_div, inv_pow] at hbound
  have hmul_p := mul_le_mul_of_nonneg_right hbound (le_of_lt (pow_pos hx_pos m))
  have hR : ((p ^ 2) ^ m)⁻¹ * (p ^ 2) ^ m = 1 := inv_mul_cancel₀ (ne_of_gt (pow_pos hx_pos m))
  rw [hR] at hmul_p
  have hL : (m : ℝ) ^ 2 * t ^ 2 * (p ^ 2) ^ m = ((m : ℝ) * p ^ (m - 2) * (1 - p ^ 2)) ^ 2 := by
    have hsplit : (p ^ 2) ^ m = (p ^ 2) ^ 2 * (p ^ (m - 2)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega
    rw [hsplit]
    simp only [t]
    field_simp [ne_of_gt hx_pos]
  rw [hL] at hmul_p
  have hnn : 0 ≤ (m : ℝ) * p ^ (m - 2) * (1 - p ^ 2) := by
    have h1p2 : 0 ≤ 1 - p ^ 2 := by nlinarith
    positivity
  nlinarith

/-- Base `m = 5`, `j ∈ {0, 1, 2, 3}` via four degree-6 nonnegative polynomials in `(2p-1, 2(1-p))`. -/
private lemma one_add_p_mul_binomPMF_five {j : ℕ} (hj : j < 5)
    {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) :
    (1 + p) * binomPMF 5 p j ≤ p := by
  by_cases hj4 : j = 4
  · subst hj4
    exact one_add_p_mul_binomPMF_pred_le (m := 5) (le_refl 5) hp_lo hp_hi
  · let r : ℝ := 2 * p - 1
    let u : ℝ := 2 * (1 - p)
    have hr : 0 ≤ r := by simp only [r]; linarith
    have hu : 0 ≤ u := by simp only [u]; linarith
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hid : 64 * (p - (1 + p) * binomPMF 5 p 0) =
          64 * r ^ 6 + 352 * r ^ 5 * u + 800 * r ^ 4 * u ^ 2 + 960 * r ^ 3 * u ^ 3 +
          640 * r ^ 2 * u ^ 4 + 220 * r * u ^ 5 + 29 * u ^ 6 := by
        unfold binomPMF; norm_num [Nat.choose]
        simp only [r, u]; ring
      have hpos : 0 ≤ 64 * r ^ 6 + 352 * r ^ 5 * u + 800 * r ^ 4 * u ^ 2 + 960 * r ^ 3 * u ^ 3 +
          640 * r ^ 2 * u ^ 4 + 220 * r * u ^ 5 + 29 * u ^ 6 := by positivity
      linarith
    · have hid : 64 * (p - (1 + p) * binomPMF 5 p 1) =
          64 * r ^ 6 + 352 * r ^ 5 * u + 800 * r ^ 4 * u ^ 2 + 960 * r ^ 3 * u ^ 3 +
          600 * r ^ 2 * u ^ 4 + 174 * r * u ^ 5 + 17 * u ^ 6 := by
        unfold binomPMF; norm_num [Nat.choose]
        simp only [r, u]; ring
      have hpos : 0 ≤ 64 * r ^ 6 + 352 * r ^ 5 * u + 800 * r ^ 4 * u ^ 2 + 960 * r ^ 3 * u ^ 3 +
          600 * r ^ 2 * u ^ 4 + 174 * r * u ^ 5 + 17 * u ^ 6 := by positivity
      linarith
    · have hid : 64 * (p - (1 + p) * binomPMF 5 p 2) =
          64 * r ^ 6 + 352 * r ^ 5 * u + 800 * r ^ 4 * u ^ 2 + 800 * r ^ 3 * u ^ 3 +
          360 * r ^ 2 * u ^ 4 + 64 * r * u ^ 5 + 2 * u ^ 6 := by
        unfold binomPMF; norm_num [Nat.choose]
        simp only [r, u]; ring
      have hpos : 0 ≤ 64 * r ^ 6 + 352 * r ^ 5 * u + 800 * r ^ 4 * u ^ 2 + 800 * r ^ 3 * u ^ 3 +
          360 * r ^ 2 * u ^ 4 + 64 * r * u ^ 5 + 2 * u ^ 6 := by positivity
      linarith
    · have hid : 64 * (p - (1 + p) * binomPMF 5 p 3) =
          64 * r ^ 6 + 352 * r ^ 5 * u + 480 * r ^ 4 * u ^ 2 + 240 * r ^ 3 * u ^ 3 +
          40 * r ^ 2 * u ^ 4 + 4 * r * u ^ 5 + 2 * u ^ 6 := by
        unfold binomPMF; norm_num [Nat.choose]
        simp only [r, u]; ring
      have hpos : 0 ≤ 64 * r ^ 6 + 352 * r ^ 5 * u + 480 * r ^ 4 * u ^ 2 + 240 * r ^ 3 * u ^ 3 +
          40 * r ^ 2 * u ^ 4 + 4 * r * u ^ 5 + 2 * u ^ 6 := by positivity
      linarith

/-- Full inductive lemma: `(1 + p) * b_{m, p}(j) ≤ p` for ALL `m ≥ 5`, `j < m`, `p ∈ [1/2, 1]`. -/
theorem one_add_p_mul_binomPMF_le {m : ℕ} (hm : 5 ≤ m) :
    ∀ {j : ℕ}, j < m → ∀ {p : ℝ}, 1 / 2 ≤ p → p ≤ 1 → (1 + p) * binomPMF m p j ≤ p := by
  induction m, hm using Nat.le_induction with
  | base =>
      intro j hj p hp_lo hp_hi
      exact one_add_p_mul_binomPMF_five hj hp_lo hp_hi
  | succ m hm5 ih =>
      intro j hj p hp_lo hp_hi
      by_cases hjm : j = m
      · subst hjm
        have h := one_add_p_mul_binomPMF_pred_le (m := j + 1) (by omega) hp_lo hp_hi
        rwa [Nat.add_sub_cancel] at h
      · cases j with
        | zero =>
            have h0 : binomPMF (m + 1) p 0 = (1 - p) * binomPMF m p 0 := by
              unfold binomPMF; simp [pow_succ]; ring
            rw [h0]
            have hih := ih (by omega : 0 < m) hp_lo hp_hi
            have hpmf_nn : 0 ≤ binomPMF m p 0 := by
              unfold binomPMF
              have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi
              positivity
            have h1p_le : 1 - p ≤ 1 := by linarith
            have h1ap : 0 ≤ 1 + p := by linarith
            have hmul : (1 + p) * ((1 - p) * binomPMF m p 0) ≤ (1 + p) * binomPMF m p 0 := by
              have hle : (1 - p) * binomPMF m p 0 ≤ binomPMF m p 0 := by nlinarith
              exact mul_le_mul_of_nonneg_left hle h1ap
            exact le_trans hmul hih
        | succ j' =>
            rw [binomPMF_pascal_step m j' p]
            have hih1 := ih (by omega : j' < m) hp_lo hp_hi
            have hih2 := ih (by omega : j' + 1 < m) hp_lo hp_hi
            have hp0 : 0 ≤ p := by linarith
            have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi
            have hrew : (1 + p) * (p * binomPMF m p j' + (1 - p) * binomPMF m p (j' + 1)) =
                p * ((1 + p) * binomPMF m p j') + (1 - p) * ((1 + p) * binomPMF m p (j' + 1)) := by
              ring
            rw [hrew]
            nlinarith

/-! ### 3. Ten Barycentric Base Cases (`k ∈ {2, 3, 4, 5}`) & Universal `Ψ_{k, s}` Induction -/

private lemma phasePotential_le_of_num_nonneg (k s : ℕ) {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hnum : 0 ≤ ((k : ℝ) * p - binomTail k p s) * (q * (2 - q)) -
        ((k : ℝ) * q - binomTail k q s) * (p * (2 - p))) :
    phasePotential k s q ≤ phasePotential k s p := by
  unfold phasePotential
  have hdp : 0 < p * (2 - p) := by nlinarith
  have hdq : 0 < q * (2 - q) := by nlinarith
  rw [div_le_div_iff₀ hdq hdp]
  linarith

private lemma binomTail_Icc_expand (k s : ℕ) (x : ℝ) (h : s ≤ k) :
    binomTail k x s = binomPMF k x s + if s < k then binomTail k x (s + 1) else 0 := by
  unfold binomTail
  by_cases hlt : s < k
  · simp only [hlt, ↓reduceIte]
    have hsplit : Finset.Icc s k = insert s (Finset.Icc (s + 1) k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hni : s ∉ Finset.Icc (s + 1) k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hni]
  · have heq : s = k := by omega
    subst heq
    simp

/-- Barycentric base cases `k ∈ {2, 3, 4}`, `1 ≤ s ≤ k - 1` in `(t, d, w) = (p+q-1, p-q, 1-p) ≥ 0`. -/
private lemma phasePotential_mono_base_2_to_4 {k s : ℕ}
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hs1 : 1 ≤ s) (hsk : s < k)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hpq1 : 1 ≤ p + q) :
    phasePotential k s q ≤ phasePotential k s p := by
  refine phasePotential_le_of_num_nonneg k s hq0 hqp hp1 ?_
  let t : ℝ := p + q - 1
  let d : ℝ := p - q
  let w : ℝ := 1 - p
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hw : 0 ≤ w := by simp only [w]; linarith
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 2, s = 1
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hF : ∀ x : ℝ, binomTail 2 x 1 = 2 * x * (1 - x) + x ^ 2 := fun x => by
      rw [binomTail_Icc_expand 2 1 x (by omega)]; simp only [show 1 < 2 by omega, ↓reduceIte]
      rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]
    rw [hF p, hF q]; norm_num
    have hid :
        (2 * p - (2 * p * (1 - p) + p ^ 2)) * (q * (2 - q)) -
        (2 * q - (2 * q * (1 - q) + q ^ 2)) * (p * (2 - p)) =
        2 * d ^ 3 * t + 2 * d ^ 3 * w + 4 * d ^ 2 * t ^ 2 + 10 * d ^ 2 * t * w +
        6 * d ^ 2 * w ^ 2 + 2 * d * t ^ 3 + 8 * d * t ^ 2 * w + 10 * d * t * w ^ 2 +
        4 * d * w ^ 3 := by simp only [t, d, w]; ring
    rw [← sub_nonneg, hid]; positivity
  · -- k = 3, s ∈ {1, 2}
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl
    · have hF : ∀ x : ℝ, binomTail 3 x 1 = 3 * x * (1 - x) ^ 2 + 3 * x ^ 2 * (1 - x) + x ^ 3 := fun x => by
        rw [binomTail_Icc_expand 3 1 x (by omega)]; simp only [show 1 < 3 by omega, ↓reduceIte]
        rw [binomTail_Icc_expand 3 2 x (by omega)]; simp only [show 2 < 3 by omega, ↓reduceIte]
        rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]; ring
      rw [hF p, hF q]; norm_num
      have hid :
          (3 * p - (3 * p * (1 - p) ^ 2 + 3 * p ^ 2 * (1 - p) + p ^ 3)) * (q * (2 - q)) -
          (3 * q - (3 * q * (1 - q) ^ 2 + 3 * q ^ 2 * (1 - q) + q ^ 3)) * (p * (2 - p)) =
          4 * d ^ 4 * t + 4 * d ^ 4 * w + 11 * d ^ 3 * t ^ 2 + 32 * d ^ 3 * t * w +
          21 * d ^ 3 * w ^ 2 + 10 * d ^ 2 * t ^ 3 + 48 * d ^ 2 * t ^ 2 * w +
          72 * d ^ 2 * t * w ^ 2 + 34 * d ^ 2 * w ^ 3 + 3 * d * t ^ 4 + 20 * d * t ^ 3 * w +
          48 * d * t ^ 2 * w ^ 2 + 48 * d * t * w ^ 3 + 17 * d * w ^ 4 := by
        simp only [t, d, w]; ring
      rw [← sub_nonneg, hid]; positivity
    · have hF : ∀ x : ℝ, binomTail 3 x 2 = 3 * x ^ 2 * (1 - x) + x ^ 3 := fun x => by
        rw [binomTail_Icc_expand 3 2 x (by omega)]; simp only [show 2 < 3 by omega, ↓reduceIte]
        rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]
      rw [hF p, hF q]; norm_num
      have hid :
          (3 * p - (3 * p ^ 2 * (1 - p) + p ^ 3)) * (q * (2 - q)) -
          (3 * q - (3 * q ^ 2 * (1 - q) + q ^ 3)) * (p * (2 - p)) =
          d ^ 4 * t + d ^ 4 * w + 5 * d ^ 3 * t ^ 2 + 8 * d ^ 3 * t * w + 3 * d ^ 3 * w ^ 2 +
          7 * d ^ 2 * t ^ 3 + 21 * d ^ 2 * t ^ 2 * w + 18 * d ^ 2 * t * w ^ 2 + 4 * d ^ 2 * w ^ 3 +
          3 * d * t ^ 4 + 14 * d * t ^ 3 * w + 21 * d * t ^ 2 * w ^ 2 + 12 * d * t * w ^ 3 +
          2 * d * w ^ 4 := by simp only [t, d, w]; ring
      rw [← sub_nonneg, hid]; positivity
  · -- k = 4, s ∈ {1, 2, 3}
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · have hF : ∀ x : ℝ, binomTail 4 x 1 =
          4 * x * (1 - x) ^ 3 + 6 * x ^ 2 * (1 - x) ^ 2 + 4 * x ^ 3 * (1 - x) + x ^ 4 := fun x => by
        rw [binomTail_Icc_expand 4 1 x (by omega)]; simp only [show 1 < 4 by omega, ↓reduceIte]
        rw [binomTail_Icc_expand 4 2 x (by omega)]; simp only [show 2 < 4 by omega, ↓reduceIte]
        rw [binomTail_Icc_expand 4 3 x (by omega)]; simp only [show 3 < 4 by omega, ↓reduceIte]
        rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]; ring
      rw [hF p, hF q]; norm_num
      have hid :
          (4 * p - (4 * p * (1 - p) ^ 3 + 6 * p ^ 2 * (1 - p) ^ 2 + 4 * p ^ 3 * (1 - p) + p ^ 4)) * (q * (2 - q)) -
          (4 * q - (4 * q * (1 - q) ^ 3 + 6 * q ^ 2 * (1 - q) ^ 2 + 4 * q ^ 3 * (1 - q) + q ^ 4)) * (p * (2 - p)) =
          6 * d ^ 5 * t + 6 * d ^ 5 * w + 21 * d ^ 4 * t ^ 2 + 64 * d ^ 4 * t * w +
          43 * d ^ 4 * w ^ 2 + 28 * d ^ 3 * t ^ 3 + 140 * d ^ 3 * t ^ 2 * w +
          224 * d ^ 3 * t * w ^ 2 + 112 * d ^ 3 * w ^ 3 + 17 * d ^ 2 * t ^ 4 +
          116 * d ^ 2 * t ^ 3 * w + 294 * d ^ 2 * t ^ 2 * w ^ 2 + 320 * d ^ 2 * t * w ^ 3 +
          125 * d ^ 2 * w ^ 4 + 4 * d * t ^ 5 + 34 * d * t ^ 4 * w + 116 * d * t ^ 3 * w ^ 2 +
          196 * d * t ^ 2 * w ^ 3 + 160 * d * t * w ^ 4 + 50 * d * w ^ 5 := by
        simp only [t, d, w]; ring
      rw [← sub_nonneg, hid]; positivity
    · have hF : ∀ x : ℝ, binomTail 4 x 2 =
          6 * x ^ 2 * (1 - x) ^ 2 + 4 * x ^ 3 * (1 - x) + x ^ 4 := fun x => by
        rw [binomTail_Icc_expand 4 2 x (by omega)]; simp only [show 2 < 4 by omega, ↓reduceIte]
        rw [binomTail_Icc_expand 4 3 x (by omega)]; simp only [show 3 < 4 by omega, ↓reduceIte]
        rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]; ring
      rw [hF p, hF q]; norm_num
      have hid :
          (4 * p - (6 * p ^ 2 * (1 - p) ^ 2 + 4 * p ^ 3 * (1 - p) + p ^ 4)) * (q * (2 - q)) -
          (4 * q - (6 * q ^ 2 * (1 - q) ^ 2 + 4 * q ^ 3 * (1 - q) + q ^ 4)) * (p * (2 - p)) =
          2 * d ^ 5 * t + 2 * d ^ 5 * w + 13 * d ^ 4 * t ^ 2 + 28 * d ^ 4 * t * w +
          15 * d ^ 4 * w ^ 2 + 24 * d ^ 3 * t ^ 3 + 96 * d ^ 3 * t ^ 2 * w +
          112 * d ^ 3 * t * w ^ 2 + 40 * d ^ 3 * w ^ 3 + 17 * d ^ 2 * t ^ 4 +
          104 * d ^ 2 * t ^ 3 * w + 210 * d ^ 2 * t ^ 2 * w ^ 2 + 168 * d ^ 2 * t * w ^ 3 +
          45 * d ^ 2 * w ^ 4 + 4 * d * t ^ 5 + 34 * d * t ^ 4 * w + 104 * d * t ^ 3 * w ^ 2 +
          140 * d * t ^ 2 * w ^ 3 + 84 * d * t * w ^ 4 + 18 * d * w ^ 5 := by
        simp only [t, d, w]; ring
      rw [← sub_nonneg, hid]; positivity
    · have hF : ∀ x : ℝ, binomTail 4 x 3 = 4 * x ^ 3 * (1 - x) + x ^ 4 := fun x => by
        rw [binomTail_Icc_expand 4 3 x (by omega)]; simp only [show 3 < 4 by omega, ↓reduceIte]
        rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]
      rw [hF p, hF q]; norm_num
      have hid :
          (4 * p - (4 * p ^ 3 * (1 - p) + p ^ 4)) * (q * (2 - q)) -
          (4 * q - (4 * q ^ 3 * (1 - q) + q ^ 4)) * (p * (2 - p)) =
          2 * d ^ 5 * t + 2 * d ^ 5 * w + 7 * d ^ 4 * t ^ 2 + 16 * d ^ 4 * t * w +
          9 * d ^ 4 * w ^ 2 + 12 * d ^ 3 * t ^ 3 + 36 * d ^ 3 * t ^ 2 * w +
          40 * d ^ 3 * t * w ^ 2 + 16 * d ^ 3 * w ^ 3 + 11 * d ^ 2 * t ^ 4 +
          44 * d ^ 2 * t ^ 3 * w + 66 * d ^ 2 * t ^ 2 * w ^ 2 + 48 * d ^ 2 * t * w ^ 3 +
          15 * d ^ 2 * w ^ 4 + 4 * d * t ^ 5 + 22 * d * t ^ 4 * w + 44 * d * t ^ 3 * w ^ 2 +
          44 * d * t ^ 2 * w ^ 3 + 24 * d * t * w ^ 4 + 6 * d * w ^ 5 := by
        simp only [t, d, w]; ring
      rw [← sub_nonneg, hid]; positivity

/-- Barycentric base cases `k = 5, s ∈ {1, 2}`. -/
private lemma phasePotential_mono_base_5_lo {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hpq1 : 1 ≤ p + q) :
    phasePotential 5 s q ≤ phasePotential 5 s p := by
  refine phasePotential_le_of_num_nonneg 5 s hq0 hqp hp1 ?_
  let t : ℝ := p + q - 1
  let d : ℝ := p - q
  let w : ℝ := 1 - p
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hw : 0 ≤ w := by simp only [w]; linarith
  have hs_cases : s = 1 ∨ s = 2 := by omega
  rcases hs_cases with rfl | rfl
  · have hF : ∀ x : ℝ, binomTail 5 x 1 =
        5 * x * (1 - x) ^ 4 + 10 * x ^ 2 * (1 - x) ^ 3 +
        10 * x ^ 3 * (1 - x) ^ 2 + 5 * x ^ 4 * (1 - x) + x ^ 5 := fun x => by
      rw [binomTail_Icc_expand 5 1 x (by omega)]; simp only [show 1 < 5 by omega, ↓reduceIte]
      rw [binomTail_Icc_expand 5 2 x (by omega)]; simp only [show 2 < 5 by omega, ↓reduceIte]
      rw [binomTail_Icc_expand 5 3 x (by omega)]; simp only [show 3 < 5 by omega, ↓reduceIte]
      rw [binomTail_Icc_expand 5 4 x (by omega)]; simp only [show 4 < 5 by omega, ↓reduceIte]
      rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]; ring
    rw [hF p, hF q]; norm_num
    have hid :
        (5 * p - (5 * p * (1 - p) ^ 4 + 10 * p ^ 2 * (1 - p) ^ 3 +
          10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5)) * (q * (2 - q)) -
        (5 * q - (5 * q * (1 - q) ^ 4 + 10 * q ^ 2 * (1 - q) ^ 3 +
          10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) + q ^ 5)) * (p * (2 - p)) =
        8 * d ^ 6 * t + 8 * d ^ 6 * w + 34 * d ^ 5 * t ^ 2 + 106 * d ^ 5 * t * w +
        72 * d ^ 5 * w ^ 2 + 60 * d ^ 4 * t ^ 3 + 305 * d ^ 4 * t ^ 2 * w +
        500 * d ^ 4 * t * w ^ 2 + 255 * d ^ 4 * w ^ 3 + 55 * d ^ 3 * t ^ 4 +
        380 * d ^ 3 * t ^ 3 * w + 980 * d ^ 3 * t ^ 2 * w ^ 2 + 1100 * d ^ 3 * t * w ^ 3 +
        445 * d ^ 3 * w ^ 4 + 26 * d ^ 2 * t ^ 5 + 225 * d ^ 2 * t ^ 4 * w +
        780 * d ^ 2 * t ^ 3 * w ^ 2 + 1350 * d ^ 2 * t ^ 2 * w ^ 3 + 1150 * d ^ 2 * t * w ^ 4 +
        381 * d ^ 2 * w ^ 5 + 5 * d * t ^ 6 + 52 * d * t ^ 5 * w + 225 * d * t ^ 4 * w ^ 2 +
        520 * d * t ^ 3 * w ^ 3 + 675 * d * t ^ 2 * w ^ 4 + 460 * d * t * w ^ 5 +
        127 * d * w ^ 6 := by simp only [t, d, w]; ring
    rw [← sub_nonneg, hid]; positivity
  · have hF : ∀ x : ℝ, binomTail 5 x 2 =
        10 * x ^ 2 * (1 - x) ^ 3 + 10 * x ^ 3 * (1 - x) ^ 2 +
        5 * x ^ 4 * (1 - x) + x ^ 5 := fun x => by
      rw [binomTail_Icc_expand 5 2 x (by omega)]; simp only [show 2 < 5 by omega, ↓reduceIte]
      rw [binomTail_Icc_expand 5 3 x (by omega)]; simp only [show 3 < 5 by omega, ↓reduceIte]
      rw [binomTail_Icc_expand 5 4 x (by omega)]; simp only [show 4 < 5 by omega, ↓reduceIte]
      rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]; ring
    rw [hF p, hF q]; norm_num
    have hid :
        (5 * p - (10 * p ^ 2 * (1 - p) ^ 3 + 10 * p ^ 3 * (1 - p) ^ 2 +
          5 * p ^ 4 * (1 - p) + p ^ 5)) * (q * (2 - q)) -
        (5 * q - (10 * q ^ 2 * (1 - q) ^ 3 + 10 * q ^ 3 * (1 - q) ^ 2 +
          5 * q ^ 4 * (1 - q) + q ^ 5)) * (p * (2 - p)) =
        3 * d ^ 6 * t + 3 * d ^ 6 * w + 24 * d ^ 5 * t ^ 2 + 56 * d ^ 5 * t * w +
        32 * d ^ 5 * w ^ 2 + 55 * d ^ 4 * t ^ 3 + 240 * d ^ 4 * t ^ 2 * w +
        315 * d ^ 4 * t * w ^ 2 + 130 * d ^ 4 * w ^ 3 + 55 * d ^ 3 * t ^ 4 +
        360 * d ^ 3 * t ^ 3 * w + 820 * d ^ 3 * t ^ 2 * w ^ 2 + 760 * d ^ 3 * t * w ^ 3 +
        245 * d ^ 3 * w ^ 4 + 26 * d ^ 2 * t ^ 5 + 225 * d ^ 2 * t ^ 4 * w +
        750 * d ^ 2 * t ^ 3 * w ^ 2 + 1160 * d ^ 2 * t ^ 2 * w ^ 3 + 825 * d ^ 2 * t * w ^ 4 +
        216 * d ^ 2 * w ^ 5 + 5 * d * t ^ 6 + 52 * d * t ^ 5 * w + 225 * d * t ^ 4 * w ^ 2 +
        500 * d * t ^ 3 * w ^ 3 + 580 * d * t ^ 2 * w ^ 4 + 330 * d * t * w ^ 5 +
        72 * d * w ^ 6 := by simp only [t, d, w]; ring
    rw [← sub_nonneg, hid]; positivity

/-- Barycentric base cases `k = 5, s ∈ {3, 4}`. -/
private lemma phasePotential_mono_base_5_hi {s : ℕ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hpq1 : 1 ≤ p + q) :
    phasePotential 5 s q ≤ phasePotential 5 s p := by
  refine phasePotential_le_of_num_nonneg 5 s hq0 hqp hp1 ?_
  let t : ℝ := p + q - 1
  let d : ℝ := p - q
  let w : ℝ := 1 - p
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hw : 0 ≤ w := by simp only [w]; linarith
  have hs_cases : s = 3 ∨ s = 4 := by omega
  rcases hs_cases with rfl | rfl
  · have hF : ∀ x : ℝ, binomTail 5 x 3 =
        10 * x ^ 3 * (1 - x) ^ 2 + 5 * x ^ 4 * (1 - x) + x ^ 5 := fun x => by
      rw [binomTail_Icc_expand 5 3 x (by omega)]; simp only [show 3 < 5 by omega, ↓reduceIte]
      rw [binomTail_Icc_expand 5 4 x (by omega)]; simp only [show 4 < 5 by omega, ↓reduceIte]
      rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]; ring
    rw [hF p, hF q]; norm_num
    have hid :
        (5 * p - (10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5)) * (q * (2 - q)) -
        (5 * q - (10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) + q ^ 5)) * (p * (2 - p)) =
        3 * d ^ 6 * t + 3 * d ^ 6 * w + 14 * d ^ 5 * t ^ 2 + 36 * d ^ 5 * t * w +
        22 * d ^ 5 * w ^ 2 + 35 * d ^ 4 * t ^ 3 + 130 * d ^ 4 * t ^ 2 * w +
        155 * d ^ 4 * t * w ^ 2 + 60 * d ^ 4 * w ^ 3 + 45 * d ^ 3 * t ^ 4 +
        240 * d ^ 3 * t ^ 3 * w + 430 * d ^ 3 * t ^ 2 * w ^ 2 + 320 * d ^ 3 * t * w ^ 3 +
        85 * d ^ 3 * w ^ 4 + 26 * d ^ 2 * t ^ 5 + 195 * d ^ 2 * t ^ 4 * w +
        510 * d ^ 2 * t ^ 3 * w ^ 2 + 600 * d ^ 2 * t ^ 2 * w ^ 3 + 325 * d ^ 2 * t * w ^ 4 +
        66 * d ^ 2 * w ^ 5 + 5 * d * t ^ 6 + 52 * d * t ^ 5 * w + 195 * d * t ^ 4 * w ^ 2 +
        340 * d * t ^ 3 * w ^ 3 + 300 * d * t ^ 2 * w ^ 4 + 130 * d * t * w ^ 5 +
        22 * d * w ^ 6 := by simp only [t, d, w]; ring
    rw [← sub_nonneg, hid]; positivity
  · have hF : ∀ x : ℝ, binomTail 5 x 4 = 5 * x ^ 4 * (1 - x) + x ^ 5 := fun x => by
      rw [binomTail_Icc_expand 5 4 x (by omega)]; simp only [show 4 < 5 by omega, ↓reduceIte]
      rw [binomTail_self]; unfold binomPMF; norm_num [Nat.choose]
    rw [hF p, hF q]; norm_num
    have hid :
        (5 * p - (5 * p ^ 4 * (1 - p) + p ^ 5)) * (q * (2 - q)) -
        (5 * q - (5 * q ^ 4 * (1 - q) + q ^ 5)) * (p * (2 - p)) =
        3 * d ^ 6 * t + 3 * d ^ 6 * w + 14 * d ^ 5 * t ^ 2 + 36 * d ^ 5 * t * w +
        22 * d ^ 5 * w ^ 2 + 25 * d ^ 4 * t ^ 3 + 100 * d ^ 4 * t ^ 2 * w +
        145 * d ^ 4 * t * w ^ 2 + 70 * d ^ 4 * w ^ 3 + 25 * d ^ 3 * t ^ 4 +
        120 * d ^ 3 * t ^ 3 * w + 260 * d ^ 3 * t ^ 2 * w ^ 2 + 280 * d ^ 3 * t * w ^ 3 +
        115 * d ^ 3 * w ^ 4 + 16 * d ^ 2 * t ^ 5 + 85 * d ^ 2 * t ^ 4 * w +
        210 * d ^ 2 * t ^ 3 * w ^ 2 + 320 * d ^ 2 * t ^ 2 * w ^ 3 + 275 * d ^ 2 * t * w ^ 4 +
        96 * d ^ 2 * w ^ 5 + 5 * d * t ^ 6 + 32 * d * t ^ 5 * w + 85 * d * t ^ 4 * w ^ 2 +
        140 * d * t ^ 3 * w ^ 3 + 160 * d * t ^ 2 * w ^ 4 + 110 * d * t * w ^ 5 +
        32 * d * w ^ 6 := by simp only [t, d, w]; ring
    rw [← sub_nonneg, hid]; positivity

private lemma phasePotential_mono_base_2_to_5 {k s : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (hs1 : 1 ≤ s) (hsk : s < k)
    {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hpq1 : 1 ≤ p + q) :
    phasePotential k s q ≤ phasePotential k s p := by
  by_cases hk4 : k ≤ 4
  · exact phasePotential_mono_base_2_to_4 hk2 hk4 hs1 hsk hq0 hqp hp1 hpq1
  · have hk5_eq : k = 5 := by omega
    subst hk5_eq
    by_cases hs2 : s ≤ 2
    · exact phasePotential_mono_base_5_lo hs1 hs2 hq0 hqp hp1 hpq1
    · exact phasePotential_mono_base_5_hi (by omega) (by omega) hq0 hqp hp1 hpq1

/-- **Main Theorem of Module 5:** For ALL `k ≥ 2`, `0 ≤ s ≤ k`, and high-reliability
    parameters `0 < q < p < 1`, `1 ≤ p + q`, the separated potential satisfies
    `Ψ_{k, s}(q) ≤ Ψ_{k, s}(p)`. -/
theorem phasePotential_mono_highRel {k : ℕ} (hk : 2 ≤ k) :
    ∀ {s : ℕ}, s ≤ k → ∀ {p q : ℝ}, 0 < q → q < p → p < 1 → 1 ≤ p + q →
      phasePotential k s q ≤ phasePotential k s p := by
  induction k, hk using Nat.le_induction with
  | base =>
      intro s hs p q hq0 hqp hp1 hpq1
      by_cases hs0 : s = 0
      · subst hs0; exact phasePotential_mono_zero 2 hq0 hqp hp1
      · by_cases hs2 : s = 2
        · subst hs2; exact phasePotential_mono_self (le_refl 2) hq0 hqp hp1
        · exact phasePotential_mono_base_2_to_5 (le_refl 2) (by omega) (by omega) (by omega)
            hq0 hqp hp1 hpq1
  | succ k hk2 ih =>
      intro s hs p q hq0 hqp hp1 hpq1
      by_cases hs0 : s = 0
      · subst hs0; exact phasePotential_mono_zero (k + 1) hq0 hqp hp1
      · by_cases hsk1 : s = k + 1
        · subst hsk1; exact phasePotential_mono_self (by omega) hq0 hqp hp1
        · by_cases hk5 : k + 1 ≤ 5
          · exact phasePotential_mono_base_2_to_5 (by omega) hk5 (by omega) (by omega)
              hq0 hqp hp1 hpq1
          · have hk_ge5 : 5 ≤ k := by omega
            have hs1 : 1 ≤ s := by omega
            have hsk : s ≤ k := by omega
            have hp0 : 0 < p := lt_trans hq0 hqp
            have hdiff := phasePotential_step_diff k s hp0 (by linarith) hq0 (by linarith) hs1 hsk
            have hih1 : 0 ≤ phasePotential k (s - 1) p - phasePotential k (s - 1) q :=
              sub_nonneg.mpr (ih (by omega) hq0 hqp hp1 hpq1)
            have hih2 : 0 ≤ phasePotential k s p - phasePotential k s q :=
              sub_nonneg.mpr (ih hsk hq0 hqp hp1 hpq1)
            have hp_half : 1 / 2 ≤ p := by linarith
            have hb_le : (1 + p) * binomPMF k p (s - 1) ≤ p :=
              one_add_p_mul_binomPMF_le hk_ge5 (by omega : s - 1 < k) hp_half (le_of_lt hp1)
            have hb_nn : 0 ≤ binomPMF k p (s - 1) := by
              unfold binomPMF
              have h1p : 0 ≤ 1 - p := by linarith
              positivity
            have h2mq : 2 - q ≤ 1 + p := by linarith
            have hrem_nn : 0 ≤ p - (2 - q) * binomPMF k p (s - 1) := by nlinarith
            have hfac_nn : 0 ≤ (p - q) / (p * (2 - p) * (2 - q)) := by
              refine div_nonneg (by linarith) ?_
              have h2p : 0 < 2 - p := by linarith
              have h2q : 0 < 2 - q := by linarith
              positivity
            have h1mq_nn : 0 ≤ 1 - q := by linarith
            have htot : 0 ≤ phasePotential (k + 1) s p - phasePotential (k + 1) s q := by
              rw [hdiff]
              have t1 := mul_nonneg (le_of_lt hq0) hih1
              have t2 := mul_nonneg h1mq_nn hih2
              have t3 := mul_nonneg hfac_nn hrem_nn
              linarith
            linarith

end AuditedMultitask

end
