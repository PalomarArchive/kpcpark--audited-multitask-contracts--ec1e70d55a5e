module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 7a: Division-Free Hypergeometric–Binomial `TP_2` & Randomized Threshold Optimality (Thm 3a)

Proves `MainTheorem3Spec (3a)`:
- Division-free Cauchy–Binet composition of `TP_2` kernels over finite ranges.
- Division-free Hypergeometric `TP_2` via falling-factorial monotonicity.
- Division-free Binomial & Binomial-convolution `PF_2` / `TP_2` via single-Bernoulli convolution
  (valid for all `0 ≤ q ≤ p ≤ 1`, including boundary cases `q = 0` and `p = 1`).
- `hyperBinomPMF_tp2` (Hypergeometric–Binomial MLRP) and normalization.
- Padding (`|A| < k → k`), exact symmetrization without permutation-group overhead, and
  division-free Neyman–Pearson threshold optimality (`Min-Budget` & `Budgeted Min-Pay`).
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. Cauchy–Binet `TP_2` Composition & Falling-Factorial Hypergeometric `TP_2` -/

/-- General 2×2 Cauchy–Binet composition for nonnegative `TP_2` kernels over `Finset.range N`. -/
lemma cauchy_binet_tp2 (N : ℕ) (A B : ℕ → ℕ → ℝ) (x₁ x₂ y₁ y₂ : ℕ)
    (hA : ∀ j₁ < N, ∀ j₂ < N, j₁ ≤ j₂ →
      A x₁ j₂ * A x₂ j₁ ≤ A x₁ j₁ * A x₂ j₂)
    (hB : ∀ j₁ < N, ∀ j₂ < N, j₁ ≤ j₂ →
      B j₁ y₂ * B j₂ y₁ ≤ B j₁ y₁ * B j₂ y₂) :
    (∑ j ∈ Finset.range N, A x₁ j * B j y₂) *
      (∑ j ∈ Finset.range N, A x₂ j * B j y₁) ≤
    (∑ j ∈ Finset.range N, A x₁ j * B j y₁) *
      (∑ j ∈ Finset.range N, A x₂ j * B j y₂) := by
  set I := Finset.range N
  have hterm : ∀ j₁ ∈ I, ∀ j₂ ∈ I,
      0 ≤ (A x₁ j₁ * A x₂ j₂ - A x₁ j₂ * A x₂ j₁) *
          (B j₁ y₁ * B j₂ y₂ - B j₁ y₂ * B j₂ y₁) := by
    intro j₁ hj₁ j₂ hj₂
    have h1 : j₁ < N := Finset.mem_range.mp hj₁
    have h2 : j₂ < N := Finset.mem_range.mp hj₂
    rcases le_total j₁ j₂ with hle | hle
    · have ha : 0 ≤ A x₁ j₁ * A x₂ j₂ - A x₁ j₂ * A x₂ j₁ :=
        sub_nonneg.mpr (hA j₁ h1 j₂ h2 hle)
      have hb : 0 ≤ B j₁ y₁ * B j₂ y₂ - B j₁ y₂ * B j₂ y₁ :=
        sub_nonneg.mpr (hB j₁ h1 j₂ h2 hle)
      exact mul_nonneg ha hb
    · have ha : A x₁ j₁ * A x₂ j₂ - A x₁ j₂ * A x₂ j₁ ≤ 0 := by
        linarith [hA j₂ h2 j₁ h1 hle]
      have hb : B j₁ y₁ * B j₂ y₂ - B j₁ y₂ * B j₂ y₁ ≤ 0 := by
        linarith [hB j₂ h2 j₁ h1 hle]
      exact mul_nonneg_of_nonpos_of_nonpos ha hb
  have hsum_nonneg :
      0 ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I,
        (A x₁ j₁ * A x₂ j₂ - A x₁ j₂ * A x₂ j₁) *
        (B j₁ y₁ * B j₂ y₂ - B j₁ y₂ * B j₂ y₁) :=
    Finset.sum_nonneg fun j₁ hj₁ => Finset.sum_nonneg fun j₂ hj₂ => hterm j₁ hj₁ j₂ hj₂
  have hid :
      ∑ j₁ ∈ I, ∑ j₂ ∈ I,
        (A x₁ j₁ * A x₂ j₂ - A x₁ j₂ * A x₂ j₁) *
        (B j₁ y₁ * B j₂ y₂ - B j₁ y₂ * B j₂ y₁) =
      2 * ((∑ j ∈ I, A x₁ j * B j y₁) * (∑ j ∈ I, A x₂ j * B j y₂) -
           (∑ j ∈ I, A x₁ j * B j y₂) * (∑ j ∈ I, A x₂ j * B j y₁)) := by
    have h1 : ∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₁ * B j₁ y₁) * (A x₂ j₂ * B j₂ y₂) =
        (∑ j ∈ I, A x₁ j * B j y₁) * (∑ j ∈ I, A x₂ j * B j y₂) := by
      rw [Finset.sum_mul_sum]
    have h2 : ∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₁ * B j₁ y₂) * (A x₂ j₂ * B j₂ y₁) =
        (∑ j ∈ I, A x₁ j * B j y₂) * (∑ j ∈ I, A x₂ j * B j y₁) := by
      rw [Finset.sum_mul_sum]
    have h3 : ∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₂ * B j₂ y₂) * (A x₂ j₁ * B j₁ y₁) =
        (∑ j ∈ I, A x₁ j * B j y₂) * (∑ j ∈ I, A x₂ j * B j y₁) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    have h4 : ∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₂ * B j₂ y₁) * (A x₂ j₁ * B j₁ y₂) =
        (∑ j ∈ I, A x₁ j * B j y₁) * (∑ j ∈ I, A x₂ j * B j y₂) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    have hexp :
        ∑ j₁ ∈ I, ∑ j₂ ∈ I,
          (A x₁ j₁ * A x₂ j₂ - A x₁ j₂ * A x₂ j₁) *
          (B j₁ y₁ * B j₂ y₂ - B j₁ y₂ * B j₂ y₁) =
        (∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₁ * B j₁ y₁) * (A x₂ j₂ * B j₂ y₂)) -
        (∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₁ * B j₁ y₂) * (A x₂ j₂ * B j₂ y₁)) -
        (∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₂ * B j₂ y₂) * (A x₂ j₁ * B j₁ y₁)) +
        (∑ j₁ ∈ I, ∑ j₂ ∈ I, (A x₁ j₂ * B j₂ y₁) * (A x₂ j₁ * B j₁ y₂)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      ring
    linarith
  linarith

/-- Splitting identity for falling factorials: `a^{\underline{b + d}} = a^{\underline{b}} (a - b)^{\underline{d}}`. -/
lemma descFactorial_add_split (a b : ℕ) :
    ∀ d : ℕ, a.descFactorial (b + d) = a.descFactorial b * (a - b).descFactorial d
  | 0 => by simp
  | d + 1 => by
      rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ,
        descFactorial_add_split a b d]
      have hsub : a - (b + d) = (a - b) - d := by omega
      rw [hsub]
      ring

/-- Falling factorial is monotone in its first argument. -/
lemma descFactorial_mono_left {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    ∀ d : ℕ, a₁.descFactorial d ≤ a₂.descFactorial d
  | 0 => le_refl _
  | d + 1 => by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right ha d) (descFactorial_mono_left ha d)

/-- Division-free `TP_2` inequality for binomial coefficients on `ℕ`. -/
lemma choose_tp2 {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.choose a₁ b₂ * Nat.choose a₂ b₁ ≤ Nat.choose a₁ b₁ * Nat.choose a₂ b₂ := by
  have hfac : 0 < b₁.factorial * b₂.factorial :=
    Nat.mul_pos (Nat.factorial_pos b₁) (Nat.factorial_pos b₂)
  refine Nat.le_of_mul_le_mul_left ?_ hfac
  have hLHS :
      b₁.factorial * b₂.factorial * (Nat.choose a₁ b₂ * Nat.choose a₂ b₁) =
        a₁.descFactorial b₂ * a₂.descFactorial b₁ := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose a₁ b₂
    have h2 := Nat.descFactorial_eq_factorial_mul_choose a₂ b₁
    calc
      b₁.factorial * b₂.factorial * (Nat.choose a₁ b₂ * Nat.choose a₂ b₁)
          = (b₂.factorial * Nat.choose a₁ b₂) * (b₁.factorial * Nat.choose a₂ b₁) := by ring
      _ = a₁.descFactorial b₂ * a₂.descFactorial b₁ := by rw [← h1, ← h2]
  have hRHS :
      b₁.factorial * b₂.factorial * (Nat.choose a₁ b₁ * Nat.choose a₂ b₂) =
        a₁.descFactorial b₁ * a₂.descFactorial b₂ := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose a₁ b₁
    have h2 := Nat.descFactorial_eq_factorial_mul_choose a₂ b₂
    calc
      b₁.factorial * b₂.factorial * (Nat.choose a₁ b₁ * Nat.choose a₂ b₂)
          = (b₁.factorial * Nat.choose a₁ b₁) * (b₂.factorial * Nat.choose a₂ b₂) := by ring
      _ = a₁.descFactorial b₁ * a₂.descFactorial b₂ := by rw [← h1, ← h2]
  rw [hLHS, hRHS]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [descFactorial_add_split a₁ b₁ d, descFactorial_add_split a₂ b₁ d]
  have hmono : (a₁ - b₁).descFactorial d ≤ (a₂ - b₁).descFactorial d :=
    descFactorial_mono_left (Nat.sub_le_sub_right ha b₁) d
  calc
    a₁.descFactorial b₁ * (a₁ - b₁).descFactorial d * a₂.descFactorial b₁
        = (a₁.descFactorial b₁ * a₂.descFactorial b₁) * (a₁ - b₁).descFactorial d := by ring
    _ ≤ (a₁.descFactorial b₁ * a₂.descFactorial b₁) * (a₂ - b₁).descFactorial d :=
        Nat.mul_le_mul_left _ hmono
    _ = a₁.descFactorial b₁ * (a₂.descFactorial b₁ * (a₂ - b₁).descFactorial d) := by ring

/-- Division-free Hypergeometric `TP_2` kernel on `ℕ`. -/
lemma hypergeom_tp2_nat {m k l₁ l₂ j₁ j₂ : ℕ}
    (hl : l₁ ≤ l₂) (hl₂ : l₂ ≤ m) (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ k) :
    (Nat.choose l₁ j₂ * Nat.choose (m - l₁) (k - j₂)) *
      (Nat.choose l₂ j₁ * Nat.choose (m - l₂) (k - j₁)) ≤
    (Nat.choose l₁ j₁ * Nat.choose (m - l₁) (k - j₁)) *
      (Nat.choose l₂ j₂ * Nat.choose (m - l₂) (k - j₂)) := by
  have h1 : Nat.choose l₁ j₂ * Nat.choose l₂ j₁ ≤ Nat.choose l₁ j₁ * Nat.choose l₂ j₂ :=
    choose_tp2 hl hj
  have h2 : Nat.choose (m - l₂) (k - j₁) * Nat.choose (m - l₁) (k - j₂) ≤
      Nat.choose (m - l₂) (k - j₂) * Nat.choose (m - l₁) (k - j₁) :=
    choose_tp2 (Nat.sub_le_sub_left hl m) (Nat.sub_le_sub_left hj k)
  have _ := hl₂; have _ := hj₂
  calc
    (Nat.choose l₁ j₂ * Nat.choose (m - l₁) (k - j₂)) *
        (Nat.choose l₂ j₁ * Nat.choose (m - l₂) (k - j₁))
        = (Nat.choose l₁ j₂ * Nat.choose l₂ j₁) *
            (Nat.choose (m - l₂) (k - j₁) * Nat.choose (m - l₁) (k - j₂)) := by ring
    _ ≤ (Nat.choose l₁ j₁ * Nat.choose l₂ j₂) *
            (Nat.choose (m - l₂) (k - j₂) * Nat.choose (m - l₁) (k - j₁)) :=
        Nat.mul_le_mul h1 h2
    _ = (Nat.choose l₁ j₁ * Nat.choose (m - l₁) (k - j₁)) *
            (Nat.choose l₂ j₂ * Nat.choose (m - l₂) (k - j₂)) := by ring

/-! ### 2. Division-Free Binomial `PF_2` & Convolution `TP_2` -/

/-- Discrete convolution of sequences `f, g : ℕ → ℝ`. -/
def seqConv (f g : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (s + 1), f x * g (s - x)

/-- Toeplitz shift kernel `T_f(x, s) = f(s - x)` for `x ≤ s`, else `0`. -/
def shiftKernel (f : ℕ → ℝ) (x s : ℕ) : ℝ :=
  if x ≤ s then f (s - x) else 0

/-- Polya-frequency of order 2 (`PF_2`): the Toeplitz shift kernel of `f` is `TP_2`. -/
def IsPF2 (f : ℕ → ℝ) : Prop :=
  ∀ x₁ x₂ s₁ s₂ : ℕ, x₁ ≤ x₂ → s₁ ≤ s₂ →
    shiftKernel f x₁ s₂ * shiftKernel f x₂ s₁ ≤
      shiftKernel f x₁ s₁ * shiftKernel f x₂ s₂

/-- Single Bernoulli PMF on `ℕ`. -/
def bernPMF (r : ℝ) (x : ℕ) : ℝ :=
  if x = 0 then 1 - r else if x = 1 then r else 0

lemma seqConv_comm (f g : ℕ → ℝ) (s : ℕ) : seqConv f g s = seqConv g f s := by
  unfold seqConv
  refine Finset.sum_nbij (fun x => s - x) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  · intro x₁ hx₁ x₂ hx₂ h
    dsimp only at h
    have h1 := Finset.mem_range.mp hx₁
    have h2 := Finset.mem_range.mp hx₂
    omega
  · intro y hy
    have hy' : y < s + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hy)
    refine ⟨s - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    dsimp only; omega
  · intro x hx
    have h1 := Finset.mem_range.mp hx
    have hsub : s - (s - x) = x := by omega
    rw [hsub, mul_comm]

lemma seqConv_assoc (f g h : ℕ → ℝ) (s : ℕ) :
    seqConv (seqConv f g) h s = seqConv f (seqConv g h) s := by
  unfold seqConv
  have hL :
      ∑ u ∈ Finset.range (s + 1), (∑ x ∈ Finset.range (u + 1), f x * g (u - x)) * h (s - u) =
      ∑ u ∈ Finset.range (s + 1), ∑ x ∈ Finset.range (s + 1),
        if x ≤ u then f x * g (u - x) * h (s - u) else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_mul]
    have hu' : u < s + 1 := Finset.mem_range.mp hu
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (s + 1)).filter (fun x => x ≤ u) = Finset.range (u + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  have hR :
      ∑ x ∈ Finset.range (s + 1), f x * ∑ y ∈ Finset.range (s - x + 1), g y * h (s - x - y) =
      ∑ x ∈ Finset.range (s + 1), ∑ u ∈ Finset.range (s + 1),
        if x ≤ u then f x * g (u - x) * h (s - u) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x < s + 1 := Finset.mem_range.mp hx
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun y => x + y) ?_ ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_range.mp hy
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro y₁ _ y₂ _ h; dsimp only at h; omega
    · intro u hu
      have hu' := Finset.mem_coe.mp hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu'
      refine ⟨u - x, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro y hy
      have hy' := Finset.mem_range.mp hy
      have h1 : x + y - x = y := by omega
      have h2 : s - (x + y) = s - x - y := by omega
      rw [h1, h2]; ring
  rw [hL, hR, Finset.sum_comm]

lemma shiftKernel_conv_eq_sum (f g : ℕ → ℝ) (N x s : ℕ) (hs : s < N) :
    shiftKernel (seqConv f g) x s =
      ∑ y ∈ Finset.range N, shiftKernel f x y * shiftKernel g y s := by
  by_cases hxs : x ≤ s
  · simp only [shiftKernel, hxs, ↓reduceIte, seqConv]
    have hsplit :
        ∑ y ∈ Finset.range N, (if x ≤ y then f (y - x) else 0) * (if y ≤ s then g (s - y) else 0) =
        ∑ y ∈ (Finset.range N).filter (fun y => x ≤ y ∧ y ≤ s), f (y - x) * g (s - y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ s <;> simp [h1, h2]
    rw [hsplit]
    refine Finset.sum_nbij (fun u => x + u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu' := Finset.mem_range.mp hu
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro u₁ _ u₂ _ h; dsimp only at h; omega
    · intro y hy
      have hy' := Finset.mem_coe.mp hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy'
      refine ⟨y - x, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro u hu
      have hu' := Finset.mem_range.mp hu
      have h1 : x + u - x = u := by omega
      have h2 : s - (x + u) = s - x - u := by omega
      rw [h1, h2]
  · simp only [shiftKernel, hxs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : x ≤ y
    · have h2 : ¬ y ≤ s := by omega
      simp [h1, h2]
    · simp [h1]

lemma isPF2_conv {f g : ℕ → ℝ} (hf : IsPF2 f) (hg : IsPF2 g) : IsPF2 (seqConv f g) := by
  intro x₁ x₂ s₁ s₂ hx hs
  set N := s₂ + 1
  have hs1 : s₁ < N := by omega
  have hs2 : s₂ < N := by omega
  rw [shiftKernel_conv_eq_sum f g N x₁ s₂ hs2,
      shiftKernel_conv_eq_sum f g N x₂ s₁ hs1,
      shiftKernel_conv_eq_sum f g N x₁ s₁ hs1,
      shiftKernel_conv_eq_sum f g N x₂ s₂ hs2]
  exact cauchy_binet_tp2 N (shiftKernel f) (shiftKernel g) x₁ x₂ s₁ s₂
    (fun j₁ _ j₂ _ hj => hf x₁ x₂ j₁ j₂ hx hj)
    (fun j₁ _ j₂ _ hj => hg j₁ j₂ s₁ s₂ hj hs)

lemma isPF2_bern {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsPF2 (bernPMF r) := by
  intro x₁ x₂ s₁ s₂ hx hs
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hnn : ∀ x s, 0 ≤ shiftKernel (bernPMF r) x s := by
    intro x s
    unfold shiftKernel bernPMF
    split_ifs <;> linarith
  rcases eq_or_lt_of_le hx with rfl | hxl
  · ring_nf; exact le_refl _
  rcases eq_or_lt_of_le hs with rfl | hsl
  · ring_nf; exact le_refl _
  have hzero : shiftKernel (bernPMF r) x₁ s₂ * shiftKernel (bernPMF r) x₂ s₁ = 0 := by
    by_cases hA : shiftKernel (bernPMF r) x₁ s₂ = 0
    · rw [hA, zero_mul]
    · by_cases hB : shiftKernel (bernPMF r) x₂ s₁ = 0
      · rw [hB, mul_zero]
      · exfalso
        unfold shiftKernel bernPMF at hA hB
        have h1 : x₁ ≤ s₂ ∧ (s₂ - x₁ = 0 ∨ s₂ - x₁ = 1) := by
          split_ifs at hA with hc1 hc2 hc3
          · exact ⟨hc1, Or.inl hc2⟩
          · exact ⟨hc1, Or.inr hc3⟩
          · exact absurd rfl hA
          · exact absurd rfl hA
        have h2 : x₂ ≤ s₁ ∧ (s₁ - x₂ = 0 ∨ s₁ - x₂ = 1) := by
          split_ifs at hB with hc1 hc2 hc3
          · exact ⟨hc1, Or.inl hc2⟩
          · exact ⟨hc1, Or.inr hc3⟩
          · exact absurd rfl hB
          · exact absurd rfl hB
        omega
  rw [hzero]
  exact mul_nonneg (hnn x₁ s₁) (hnn x₂ s₂)

lemma isPF2_binomPMF_zero (r : ℝ) : IsPF2 (binomPMF 0 r) := by
  intro x₁ x₂ s₁ s₂ hx hs
  have hnn : ∀ x s, 0 ≤ shiftKernel (binomPMF 0 r) x s := by
    intro x s
    unfold shiftKernel binomPMF
    split_ifs with h
    · cases hsx : s - x <;> simp
    · exact le_refl _
  rcases eq_or_lt_of_le hx with rfl | hxl
  · ring_nf; exact le_refl _
  rcases eq_or_lt_of_le hs with rfl | hsl
  · ring_nf; exact le_refl _
  have hzero : shiftKernel (binomPMF 0 r) x₁ s₂ * shiftKernel (binomPMF 0 r) x₂ s₁ = 0 := by
    by_cases hA : shiftKernel (binomPMF 0 r) x₁ s₂ = 0
    · rw [hA, zero_mul]
    · by_cases hB : shiftKernel (binomPMF 0 r) x₂ s₁ = 0
      · rw [hB, mul_zero]
      · exfalso
        unfold shiftKernel binomPMF at hA hB
        have h1 : x₁ ≤ s₂ ∧ s₂ - x₁ = 0 := by
          split_ifs at hA with hc1
          · refine ⟨hc1, ?_⟩
            by_contra hne
            have hpos : 0 < s₂ - x₁ := Nat.pos_of_ne_zero hne
            rw [Nat.choose_eq_zero_of_lt hpos] at hA
            simp at hA
          · exact absurd rfl hA
        have h2 : x₂ ≤ s₁ ∧ s₁ - x₂ = 0 := by
          split_ifs at hB with hc1
          · refine ⟨hc1, ?_⟩
            by_contra hne
            have hpos : 0 < s₁ - x₂ := Nat.pos_of_ne_zero hne
            rw [Nat.choose_eq_zero_of_lt hpos] at hB
            simp at hB
          · exact absurd rfl hB
        omega
  rw [hzero]
  exact mul_nonneg (hnn x₁ s₁) (hnn x₂ s₂)

lemma binomPMF_succ_eq_conv_bern (n : ℕ) (r : ℝ) (s : ℕ) :
    binomPMF (n + 1) r s = seqConv (binomPMF n r) (bernPMF r) s := by
  unfold seqConv
  cases s with
  | zero =>
      simp [binomPMF, bernPMF, pow_succ]
  | succ s =>
      have hterm : ∀ x ∈ Finset.range (s + 2),
          binomPMF n r x * bernPMF r (s + 1 - x) =
            (if x = s + 1 then binomPMF n r (s + 1) * (1 - r) else 0) +
            (if x = s then binomPMF n r s * r else 0) := by
        intro x hx
        have hx' := Finset.mem_range.mp hx
        unfold bernPMF
        by_cases h1 : x = s + 1
        · subst h1; simp
        · by_cases h2 : x = s
          · subst h2; simp
          · have ha : s + 1 - x ≠ 0 := by omega
            have hb : s + 1 - x ≠ 1 := by omega
            simp [h1, h2, ha, hb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hs1 : s + 1 ∈ Finset.range (s + 2) := Finset.mem_range.mpr (by omega)
      have hs0 : s ∈ Finset.range (s + 2) := Finset.mem_range.mpr (by omega)
      simp only [Finset.sum_ite_eq', hs1, hs0, ↓reduceIte]
      unfold binomPMF
      by_cases hlt : n < s + 1
      · by_cases heq : n = s
        · subst heq
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
          simp [Nat.choose_self, pow_succ]
        · have hlt2 : n < s := by omega
          have hlt3 : n + 1 < s + 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt2,
              Nat.choose_eq_zero_of_lt hlt3]
          simp
      · have hle : s + 1 ≤ n := Nat.not_lt.mp hlt
        rw [Nat.choose_succ_succ n s, Nat.cast_add]
        have he1 : n + 1 - (s + 1) = n - s := by omega
        have he2 : n - s = (n - (s + 1)) + 1 := by omega
        rw [he1, he2, pow_succ, pow_succ]
        ring

lemma isPF2_binomPMF (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsPF2 (binomPMF n r) := by
  induction n with
  | zero => exact isPF2_binomPMF_zero r
  | succ n ih =>
      have heq : binomPMF (n + 1) r = seqConv (binomPMF n r) (bernPMF r) :=
        funext (binomPMF_succ_eq_conv_bern n r)
      rw [heq]
      exact isPF2_conv ih (isPF2_bern hr0 hr1)

lemma binomPMF_add_eq_conv (a b : ℕ) (r : ℝ) :
    binomPMF (a + b) r = seqConv (binomPMF a r) (binomPMF b r) := by
  induction b with
  | zero =>
      ext s
      simp only [Nat.add_zero, seqConv]
      have hterm : ∀ x ∈ Finset.range (s + 1),
          binomPMF a r x * binomPMF 0 r (s - x) = if x = s then binomPMF a r s else 0 := by
        intro x hx
        have hx' := Finset.mem_range.mp hx
        by_cases hxs : x = s
        · subst hxs; simp [binomPMF]
        · have hpos : 0 < s - x := by omega
          simp [hxs, binomPMF, Nat.choose_eq_zero_of_lt hpos]
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.mem_range]
  | succ b ih =>
      rw [← Nat.add_assoc]
      ext s
      rw [binomPMF_succ_eq_conv_bern (a + b) r s, ih]
      have hsub : binomPMF (b + 1) r = seqConv (binomPMF b r) (bernPMF r) :=
        funext (binomPMF_succ_eq_conv_bern b r)
      rw [hsub, seqConv_assoc]

/-! ### 3. Division-Free Hypergeometric–Binomial `TP_2` (`MainTheorem3Spec (3a-i)`) -/

/-- Division-free `TP_2` comparison between `Bin(d, q)` and `Bin(d, p)` for `0 ≤ q ≤ p ≤ 1`. -/
lemma binomPMF_param_tp2 (d : ℕ) {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) :
    binomPMF d q x₂ * binomPMF d p x₁ ≤ binomPMF d q x₁ * binomPMF d p x₂ := by
  by_cases hx2 : d < x₂
  · unfold binomPMF
    rw [Nat.choose_eq_zero_of_lt hx2]
    simp
  · have hx2le : x₂ ≤ d := Nat.not_lt.mp hx2
    obtain ⟨Δ, rfl⟩ := Nat.exists_eq_add_of_le hx
    have hsub : d - x₁ = (d - (x₁ + Δ)) + Δ := by omega
    unfold binomPMF
    rw [hsub, pow_add, pow_add, pow_add, pow_add]
    have hqp_prod : q * (1 - p) ≤ p * (1 - q) := by nlinarith
    have hqp_nn : 0 ≤ q * (1 - p) := mul_nonneg hq0 (sub_nonneg.mpr hp1)
    have hpow : (q * (1 - p)) ^ Δ ≤ (p * (1 - q)) ^ Δ :=
      pow_le_pow_left₀ hqp_nn hqp_prod Δ
    have hbase :
        0 ≤ ((Nat.choose d (x₁ + Δ) : ℝ) * (Nat.choose d x₁ : ℝ)) *
          (q ^ x₁ * p ^ x₁ * (1 - q) ^ (d - (x₁ + Δ)) * (1 - p) ^ (d - (x₁ + Δ))) := by
      have hp0 : 0 ≤ p := le_trans hq0 hqp
      have h1q : 0 ≤ 1 - q := by linarith
      have h1p : 0 ≤ 1 - p := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hbase
    have hL :
        (Nat.choose d (x₁ + Δ) : ℝ) * (q ^ x₁ * q ^ Δ) * (1 - q) ^ (d - (x₁ + Δ)) *
          ((Nat.choose d x₁ : ℝ) * p ^ x₁ * ((1 - p) ^ (d - (x₁ + Δ)) * (1 - p) ^ Δ)) =
        ((Nat.choose d (x₁ + Δ) : ℝ) * (Nat.choose d x₁ : ℝ)) *
          (q ^ x₁ * p ^ x₁ * (1 - q) ^ (d - (x₁ + Δ)) * (1 - p) ^ (d - (x₁ + Δ))) *
          (q * (1 - p)) ^ Δ := by
      rw [mul_pow]; ring
    have hR :
        (Nat.choose d x₁ : ℝ) * q ^ x₁ * ((1 - q) ^ (d - (x₁ + Δ)) * (1 - q) ^ Δ) *
          ((Nat.choose d (x₁ + Δ) : ℝ) * (p ^ x₁ * p ^ Δ) * (1 - p) ^ (d - (x₁ + Δ))) =
        ((Nat.choose d (x₁ + Δ) : ℝ) * (Nat.choose d x₁ : ℝ)) *
          (q ^ x₁ * p ^ x₁ * (1 - q) ^ (d - (x₁ + Δ)) * (1 - p) ^ (d - (x₁ + Δ))) *
          (p * (1 - q)) ^ Δ := by
      rw [mul_pow]; ring
    rw [hL, hR]
    exact hmul

/-- Division-free `TP_2` for the Binomial convolution kernel `K_k(j, s) = Bin(j, p) * Bin(k - j, q)`. -/
lemma binomConvPMF_tp2 (k : ℕ) {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    {j₁ j₂ s₁ s₂ : ℕ} (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ k) (hs : s₁ ≤ s₂) :
    binomConvPMF j₁ (k - j₁) p q s₂ * binomConvPMF j₂ (k - j₂) p q s₁ ≤
      binomConvPMF j₁ (k - j₁) p q s₁ * binomConvPMF j₂ (k - j₂) p q s₂ := by
  have hp0 : 0 ≤ p := le_trans hq0 hqp
  have hq1 : q ≤ 1 := le_trans hqp hp1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  set r₀ := k - (j₁ + d)
  have hkj1 : k - j₁ = r₀ + d := by omega
  set F : ℕ → ℝ := seqConv (binomPMF j₁ p) (binomPMF r₀ q)
  have hF_pf2 : IsPF2 F := isPF2_conv (isPF2_binomPMF j₁ hp0 hp1) (isPF2_binomPMF r₀ hq0 hq1)
  have hrepr1 : ∀ s, binomConvPMF j₁ (k - j₁) p q s = seqConv (binomPMF d q) F s := by
    intro s
    change seqConv (binomPMF j₁ p) (binomPMF (k - j₁) q) s = seqConv (binomPMF d q) F s
    rw [hkj1, binomPMF_add_eq_conv r₀ d q, ← seqConv_assoc, seqConv_comm]
  have hrepr2 : ∀ s, binomConvPMF (j₁ + d) r₀ p q s = seqConv (binomPMF d p) F s := by
    intro s
    change seqConv (binomPMF (j₁ + d) p) (binomPMF r₀ q) s = seqConv (binomPMF d p) F s
    rw [binomPMF_add_eq_conv j₁ d p, seqConv_assoc]
    have hswap : seqConv (binomPMF d p) (binomPMF r₀ q) = seqConv (binomPMF r₀ q) (binomPMF d p) :=
      funext (seqConv_comm _ _)
    rw [hswap, ← seqConv_assoc, seqConv_comm]
  set N := s₂ + 1
  have hconv_sum : ∀ (g : ℕ → ℝ) (s : ℕ), s < N →
      seqConv g F s = ∑ x ∈ Finset.range N, g x * shiftKernel F x s := by
    intro g s hsN
    unfold seqConv shiftKernel
    have hfilt : (Finset.range N).filter (fun x => x ≤ s) = Finset.range (s + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  set A : ℕ → ℕ → ℝ := fun idx x => if idx = 0 then binomPMF d q x else binomPMF d p x
  have hs1N : s₁ < N := by omega
  have hs2N : s₂ < N := by omega
  rw [hrepr1 s₂, hrepr2 s₁, hrepr1 s₁, hrepr2 s₂,
      hconv_sum _ s₂ hs2N, hconv_sum _ s₁ hs1N, hconv_sum _ s₁ hs1N, hconv_sum _ s₂ hs2N]
  have hcb := cauchy_binet_tp2 N A (shiftKernel F) 0 1 s₁ s₂
    (fun x₁ _ x₂ _ hx => by
      simp only [A, ↓reduceIte, one_ne_zero]
      exact binomPMF_param_tp2 d hq0 hqp hp1 hx)
    (fun x₁ _ x₂ _ hx => hF_pf2 x₁ x₂ s₁ s₂ hx hs)
  simpa [A] using hcb

/-- **Main Theorem 3 (3a-i):** Division-free Hypergeometric–Binomial `TP_2` (MLRP), valid for all
    `k ≤ m`, `0 ≤ q ≤ p ≤ 1` (including `q = 0`, `p = 1`, and `k = 0`). -/
theorem hyperBinomPMF_tp2 {m k l₁ l₂ s₁ s₂ : ℕ} {p q : ℝ}
    (hkm : k ≤ m) (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    (hl : l₁ ≤ l₂) (hl₂ : l₂ ≤ m) (hs : s₁ ≤ s₂) :
    hyperBinomPMF m k l₁ p q s₂ * hyperBinomPMF m k l₂ p q s₁ ≤
      hyperBinomPMF m k l₁ p q s₁ * hyperBinomPMF m k l₂ p q s₂ := by
  unfold hyperBinomPMF
  set D : ℝ := (Nat.choose m k : ℝ)
  have hD_pos : 0 < D := by
    exact Nat.cast_pos.mpr (Nat.choose_pos hkm)
  set A : ℕ → ℕ → ℝ := fun ell j => ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ)
  set B : ℕ → ℕ → ℝ := fun j s => binomConvPMF j (k - j) p q s
  have hcb :
      (∑ j ∈ Finset.range (k + 1), A l₁ j * B j s₂) *
        (∑ j ∈ Finset.range (k + 1), A l₂ j * B j s₁) ≤
      (∑ j ∈ Finset.range (k + 1), A l₁ j * B j s₁) *
        (∑ j ∈ Finset.range (k + 1), A l₂ j * B j s₂) := by
    refine cauchy_binet_tp2 (k + 1) A B l₁ l₂ s₁ s₂ ?_ ?_
    · intro j₁ _ j₂ hj₂ hle
      have hj2k : j₂ ≤ k := Nat.lt_succ_iff.mp hj₂
      simp only [A]
      exact_mod_cast hypergeom_tp2_nat hl hl₂ hle hj2k
    · intro j₁ _ j₂ hj₂ hle
      have hj2k : j₂ ≤ k := Nat.lt_succ_iff.mp hj₂
      exact binomConvPMF_tp2 k hq0 hqp hp1 hle hj2k hs
  have hdiv : ∀ u v : ℝ, (u / D) * (v / D) = (u * v) / (D * D) := fun u v => by ring
  rw [hdiv, hdiv]
  exact div_le_div_of_nonneg_right hcb (mul_nonneg (le_of_lt hD_pos) (le_of_lt hD_pos))

/-- Basic properties of `binomPMF`, `binomConvPMF`, and `hyperBinomPMF`. -/
lemma binomPMF_nonneg' (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    0 ≤ binomPMF n r j := by
  unfold binomPMF
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  positivity

lemma binomPMF_eq_zero_gt (n : ℕ) (r : ℝ) {j : ℕ} (hj : n < j) :
    binomPMF n r j = 0 := by
  unfold binomPMF
  rw [Nat.choose_eq_zero_of_lt hj]
  simp

lemma binomPMF_sum_one' (n : ℕ) (r : ℝ) :
    ∑ j ∈ Finset.range (n + 1), binomPMF n r j = 1 := by
  have h := add_pow r (1 - r) n
  have h1 : (r + (1 - r)) ^ n = 1 := by ring_nf
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomPMF; ring

lemma binomConvPMF_nonneg (j r : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    0 ≤ binomConvPMF j r p q s := by
  unfold binomConvPMF
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (binomPMF_nonneg' j hp0 hp1 x) (binomPMF_nonneg' r hq0 hq1 (s - x))

lemma binomConvPMF_eq_zero_gt (j r : ℕ) (p q : ℝ) {s : ℕ} (hs : j + r < s) :
    binomConvPMF j r p q s = 0 := by
  unfold binomConvPMF
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : j < x
  · rw [binomPMF_eq_zero_gt j p hx, zero_mul]
  · have hrx : r < s - x := by omega
    rw [binomPMF_eq_zero_gt r q hrx, mul_zero]

lemma binomConvPMF_sum_one (j r : ℕ) (p q : ℝ) :
    ∑ s ∈ Finset.range (j + r + 1), binomConvPMF j r p q s = 1 := by
  unfold binomConvPMF
  have h1 :
      ∑ s ∈ Finset.range (j + r + 1), ∑ x ∈ Finset.range (s + 1),
        binomPMF j p x * binomPMF r q (s - x) =
      ∑ s ∈ Finset.range (j + r + 1), ∑ x ∈ Finset.range (j + 1),
        if x ≤ s then binomPMF j p x * binomPMF r q (s - x) else 0 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [← Finset.sum_filter]
    have hsplit :
        ∑ x ∈ Finset.range (s + 1), binomPMF j p x * binomPMF r q (s - x) =
        ∑ x ∈ (Finset.range (s + 1)).filter (fun x => x ≤ j), binomPMF j p x * binomPMF r q (s - x) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      have hxgt : j < x := by
        simp only [Finset.mem_filter] at hnot
        have : ¬ x ≤ j := fun hle => hnot ⟨hx, hle⟩
        omega
      rw [binomPMF_eq_zero_gt j p hxgt, zero_mul]
    rw [hsplit]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ x ∈ Finset.range (j + 1), ∑ s ∈ Finset.range (j + r + 1),
        (if x ≤ s then binomPMF j p x * binomPMF r q (s - x) else 0) =
      (∑ x ∈ Finset.range (j + 1), binomPMF j p x) *
      (∑ y ∈ Finset.range (r + 1), binomPMF r q y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hsub :
        ∑ s ∈ (Finset.range (j + r + 1)).filter (fun s => x ≤ s),
          binomPMF j p x * binomPMF r q (s - x) =
        ∑ s ∈ (Finset.range (j + r + 1)).filter (fun s => x ≤ s ∧ s ≤ x + r),
          binomPMF j p x * binomPMF r q (s - x) := by
      symm
      refine Finset.sum_subset ?_ fun s hs hnot => ?_
      · intro s hs; simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1⟩
      · simp only [Finset.mem_filter] at hs hnot
        have hgt : r < s - x := by
          have : ¬ s ≤ x + r := fun hle => hnot ⟨hs.1, hs.2, hle⟩
          omega
        rw [binomPMF_eq_zero_gt r q hgt, mul_zero]
    rw [hsub]
    refine Finset.sum_nbij (fun s => s - x) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂; omega
    · intro y hy
      have hy' : y < r + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      refine ⟨x + y, Finset.mem_coe.mpr (by simp only [Finset.mem_filter, Finset.mem_range]; omega), ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  rw [h2, binomPMF_sum_one', binomPMF_sum_one', mul_one]

lemma hyperBinomPMF_nonneg (m k ell : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    0 ≤ hyperBinomPMF m k ell p q s := by
  unfold hyperBinomPMF
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg _)
  exact mul_nonneg (Nat.cast_nonneg _) (binomConvPMF_nonneg j (k - j) hp0 hp1 hq0 hq1 s)

lemma hyperBinomPMF_eq_zero_gt (m k ell : ℕ) (p q : ℝ) {s : ℕ} (hs : k < s) :
    hyperBinomPMF m k ell p q s = 0 := by
  unfold hyperBinomPMF
  have hzero :
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
          binomConvPMF j (k - j) p q s = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgt : j + (k - j) < s := by omega
    rw [binomConvPMF_eq_zero_gt j (k - j) p q hgt, mul_zero]
  rw [hzero, zero_div]

lemma hyperBinomPMF_sum_one {m k ell : ℕ} (hkm : k ≤ m) (hell : ell ≤ m) (p q : ℝ) :
    ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k ell p q s = 1 := by
  unfold hyperBinomPMF
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have hinner :
      ∑ j ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
          binomConvPMF j (k - j) p q s =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum]
    have heq : j + (k - j) = k := by omega
    have hsum := binomConvPMF_sum_one j (k - j) p q
    rw [heq] at hsum
    rw [hsum, mul_one]
  rw [hinner]
  have hvand :
      (∑ j ∈ Finset.range (k + 1), Nat.choose ell j * Nat.choose (m - ell) (k - j)) =
        Nat.choose m k := by
    have h := Nat.add_choose_eq ell (m - ell) k
    have hm : ell + (m - ell) = m := by omega
    rw [hm] at h
    rw [h]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose ell a * Nat.choose (m - ell) b)]
  have hcast :
      (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ)) =
      (Nat.choose m k : ℝ) := by
    exact_mod_cast hvand
  rw [hcast]
  exact mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hkm)))

lemma hyperBinomPMF_at_m {m k : ℕ} (hkm : k ≤ m) (p q : ℝ) (s : ℕ) :
    hyperBinomPMF m k m p q s = binomPMF k p s := by
  unfold hyperBinomPMF
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((Nat.choose m j * Nat.choose (m - m) (k - j) : ℕ) : ℝ) *
        binomConvPMF j (k - j) p q s =
      if j = k then (Nat.choose m k : ℝ) * binomPMF k p s else 0 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases heq : j = k
    · subst heq
      simp only [Nat.sub_self, Nat.choose_zero_right, mul_one, ↓reduceIte]
      congr 1
      unfold binomConvPMF
      have hsub : ∀ x ∈ Finset.range (s + 1),
          binomPMF j p x * binomPMF 0 q (s - x) = if x = s then binomPMF j p s else 0 := by
        intro x hx
        have hx' := Finset.mem_range.mp hx
        by_cases hxs : x = s
        · subst hxs; simp [binomPMF]
        · have hpos : 0 < s - x := by omega
          simp [hxs, binomPMF, Nat.choose_eq_zero_of_lt hpos]
      rw [Finset.sum_congr rfl hsub]
      simp [Finset.mem_range]
    · have hpos : 0 < k - j := by omega
      simp [heq, Nat.choose_eq_zero_of_lt hpos]
  rw [Finset.sum_congr rfl hterm]
  have hkmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k]
  simp only [hkmem, ↓reduceIte]
  have hpos : (Nat.choose m k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hkm))
  field_simp [hpos]

/-! ### 4. Padding, Exact Symmetrization & Randomized Threshold Optimality (`MainTheorem3Spec (3a-ii)`) -/

/-- Exact multinomial symmetry `C(n,a) C(a,c) C(n-a, b-c) = C(n,b) C(b,c) C(n-b, a-c)`. -/
lemma choose_triple_symm (n a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hca : c ≤ a) (hcb : c ≤ b) :
    Nat.choose n a * (Nat.choose a c * Nat.choose (n - a) (b - c)) =
      Nat.choose n b * (Nat.choose b c * Nat.choose (n - b) (a - c)) := by
  by_cases hlt : n - a < b - c
  · have hlt2 : n - b < a - c := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt2]
    simp
  · have hle1 : b - c ≤ n - a := Nat.not_lt.mp hlt
    have hle2 : a - c ≤ n - b := by omega
    set d := (n - a) - (b - c)
    have hd2 : (n - b) - (a - c) = d := by omega
    have hfac : 0 < c.factorial * (a - c).factorial * (b - c).factorial * d.factorial := by
      positivity
    refine Nat.eq_of_mul_eq_mul_right hfac ?_
    have hA1 := Nat.choose_mul_factorial_mul_factorial hca
    have hA2 := Nat.choose_mul_factorial_mul_factorial hle1
    have hA3 := Nat.choose_mul_factorial_mul_factorial ha
    have hB1 := Nat.choose_mul_factorial_mul_factorial hcb
    have hB2 := Nat.choose_mul_factorial_mul_factorial hle2
    have hB3 := Nat.choose_mul_factorial_mul_factorial hb
    rw [hd2] at hB2
    have hL :
        Nat.choose n a * (Nat.choose a c * Nat.choose (n - a) (b - c)) *
          (c.factorial * (a - c).factorial * (b - c).factorial * d.factorial) = n.factorial := by
      calc
        Nat.choose n a * (Nat.choose a c * Nat.choose (n - a) (b - c)) *
            (c.factorial * (a - c).factorial * (b - c).factorial * d.factorial)
            = Nat.choose n a * (Nat.choose a c * c.factorial * (a - c).factorial) *
                (Nat.choose (n - a) (b - c) * (b - c).factorial * d.factorial) := by ring
        _ = Nat.choose n a * a.factorial * (n - a).factorial := by rw [hA1, hA2]
        _ = n.factorial := hA3
    have hR :
        Nat.choose n b * (Nat.choose b c * Nat.choose (n - b) (a - c)) *
          (c.factorial * (a - c).factorial * (b - c).factorial * d.factorial) = n.factorial := by
      calc
        Nat.choose n b * (Nat.choose b c * Nat.choose (n - b) (a - c)) *
            (c.factorial * (a - c).factorial * (b - c).factorial * d.factorial)
            = Nat.choose n b * (Nat.choose b c * c.factorial * (b - c).factorial) *
                (Nat.choose (n - b) (a - c) * (a - c).factorial * d.factorial) := by ring
        _ = Nat.choose n b * b.factorial * (n - b).factorial := by rw [hB1, hB2]
        _ = n.factorial := hB3
    rw [hL, hR]

/-- Observation probability factorizes across disjoint audit subsets. -/
lemma obsProb_union_disjoint {m : ℕ} (I : MultitaskInstance m) (S A D Y Z : Finset (Fin m))
    (hdisj : Disjoint A D) (hY : Y ⊆ A) (hZ : Z ⊆ D) :
    I.obsProb S (A ∪ D) (Y ∪ Z) = I.obsProb S A Y * I.obsProb S D Z := by
  unfold MultitaskInstance.obsProb
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hnotZ : i ∉ Z := fun h => Finset.disjoint_left.mp hdisj hi (hZ h)
    simp [Finset.mem_union, hnotZ]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hnotY : i ∉ Y := fun h => Finset.disjoint_right.mp hdisj hi (hY h)
    simp [Finset.mem_union, hnotY]

/-- Padding a smaller audit set `A ⊆ A'` preserves expected transfer for every effort subset `S`. -/
lemma sum_powerset_pad {m : ℕ} (I : MultitaskInstance m) (S A A' : Finset (Fin m))
    (hsub : A ⊆ A') (f : Finset (Fin m) → ℝ) :
    ∑ Y' ∈ A'.powerset, I.obsProb S A' Y' * f (Y' ∩ A) =
      ∑ Y ∈ A.powerset, I.obsProb S A Y * f Y := by
  set D := A' \ A
  have hAD : A ∪ D = A' := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint A D := Finset.disjoint_sdiff
  have hbij :
      ∑ Y' ∈ A'.powerset, I.obsProb S A' Y' * f (Y' ∩ A) =
      ∑ p ∈ A.powerset ×ˢ D.powerset,
        I.obsProb S A' (p.1 ∪ p.2) * f ((p.1 ∪ p.2) ∩ A) := by
    symm
    refine Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_powerset] at hp1 hp2 ⊢
      rw [← hAD]
      exact Finset.union_subset_union hp1 hp2
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨h1a, h1d⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨h2a, h2d⟩
      rw [Finset.mem_powerset] at h1a h1d h2a h2d
      have h1 : p₁.1 = p₂.1 := by
        ext x
        have hx1 : x ∈ (p₁.1 ∪ p₁.2) ∩ A ↔ x ∈ p₁.1 := by
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hA⟩
            · exact h
            · exact absurd (h1d h) (Finset.disjoint_left.mp hdisj hA)
          · intro h; exact ⟨Or.inl h, h1a h⟩
        have hx2 : x ∈ (p₂.1 ∪ p₂.2) ∩ A ↔ x ∈ p₂.1 := by
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hA⟩
            · exact h
            · exact absurd (h2d h) (Finset.disjoint_left.mp hdisj hA)
          · intro h; exact ⟨Or.inl h, h2a h⟩
        rw [← hx1, ← hx2, heq]
      have h2 : p₁.2 = p₂.2 := by
        ext x
        have hx1 : x ∈ (p₁.1 ∪ p₁.2) ∩ D ↔ x ∈ p₁.2 := by
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hD⟩
            · exact absurd (h1a h) (Finset.disjoint_right.mp hdisj hD)
            · exact h
          · intro h; exact ⟨Or.inr h, h1d h⟩
        have hx2 : x ∈ (p₂.1 ∪ p₂.2) ∩ D ↔ x ∈ p₂.2 := by
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hD⟩
            · exact absurd (h2a h) (Finset.disjoint_right.mp hdisj hD)
            · exact h
          · intro h; exact ⟨Or.inr h, h2d h⟩
        rw [← hx1, ← hx2, heq]
      exact Prod.ext h1 h2
    · intro Y' hY'
      have hY'sub : Y' ⊆ A' := Finset.mem_powerset.mp (Finset.mem_coe.mp hY')
      refine ⟨(Y' ∩ A, Y' ∩ D), Finset.mem_coe.mpr (Finset.mem_product.mpr ?_), ?_⟩
      · exact ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
               Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      · dsimp only
        rw [← Finset.inter_union_distrib_left, hAD, Finset.inter_eq_left.mpr hY'sub]
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hYsub : Y ⊆ A := Finset.mem_powerset.mp hY
  have hinner :
      ∑ Z ∈ D.powerset, I.obsProb S A' (Y ∪ Z) * f ((Y ∪ Z) ∩ A) =
      (I.obsProb S A Y * f Y) * ∑ Z ∈ D.powerset, I.obsProb S D Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hZsub : Z ⊆ D := Finset.mem_powerset.mp hZ
    have hinter : (Y ∪ Z) ∩ A = Y := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hA⟩
        · exact h
        · exact absurd (hZsub h) (Finset.disjoint_left.mp hdisj hA)
      · intro h; exact ⟨Or.inl h, hYsub h⟩
    rw [hinter, ← hAD, obsProb_union_disjoint I S A D Y Z hdisj hYsub hZsub]
    ring
  rw [hinner, obsProb_sum_one I S D, mul_one]

/-- Splitting `powersetCard r (U ∪ V)` over disjoint `U, V` by size `x = |W ∩ U|`. -/
lemma sum_powersetCard_union_disjoint {α : Type*} [DecidableEq α]
    (U V : Finset α) (hdisj : Disjoint U V) (r : ℕ) (g : Finset α → ℝ) :
    ∑ W ∈ (U ∪ V).powersetCard r, g W =
      ∑ x ∈ Finset.range (r + 1),
        ∑ W₁ ∈ U.powersetCard x, ∑ W₂ ∈ V.powersetCard (r - x), g (W₁ ∪ W₂) := by
  have hcard :
      ∑ W ∈ (U ∪ V).powersetCard r, g W =
      ∑ x ∈ Finset.range (r + 1),
        ∑ W ∈ ((U ∪ V).powersetCard r).filter (fun W => (W ∩ U).card = x), g W := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun W => (W ∩ U).card) (t := Finset.range (r + 1))]
    intro W hW
    have hWr : W.card = r := (Finset.mem_powersetCard.mp hW).2
    have hle : (W ∩ U).card ≤ W.card := Finset.card_le_card Finset.inter_subset_left
    exact Finset.mem_range.mpr (by omega)
  rw [hcard]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxr : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨h1s, h1c⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨h2s, h2c⟩
    have hpdisj : Disjoint p.1 p.2 := Disjoint.mono h1s h2s hdisj
    have hinter : (p.1 ∪ p.2) ∩ U = p.1 := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hU⟩
        · exact h
        · exact absurd (h2s h) (Finset.disjoint_left.mp hdisj hU)
      · intro h; exact ⟨Or.inl h, h1s h⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset_union h1s h2s, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hpdisj, h1c, h2c]; omega
    · rw [hinter, h1c]
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨h2a, h2b⟩
    have h1s := (Finset.mem_powersetCard.mp h1a).1
    have h1t := (Finset.mem_powersetCard.mp h1b).1
    have h2s := (Finset.mem_powersetCard.mp h2a).1
    have h2t := (Finset.mem_powersetCard.mp h2b).1
    have h1 : p₁.1 = p₂.1 := by
      ext a
      have ha1 : a ∈ (p₁.1 ∪ p₁.2) ∩ U ↔ a ∈ p₁.1 := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hU⟩
          · exact h
          · exact absurd (h1t h) (Finset.disjoint_left.mp hdisj hU)
        · intro h; exact ⟨Or.inl h, h1s h⟩
      have ha2 : a ∈ (p₂.1 ∪ p₂.2) ∩ U ↔ a ∈ p₂.1 := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hU⟩
          · exact h
          · exact absurd (h2t h) (Finset.disjoint_left.mp hdisj hU)
        · intro h; exact ⟨Or.inl h, h2s h⟩
      rw [← ha1, ← ha2, heq]
    have h2 : p₁.2 = p₂.2 := by
      ext a
      have ha1 : a ∈ (p₁.1 ∪ p₁.2) ∩ V ↔ a ∈ p₁.2 := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hV⟩
          · exact absurd (h1s h) (Finset.disjoint_right.mp hdisj hV)
          · exact h
        · intro h; exact ⟨Or.inr h, h1t h⟩
      have ha2 : a ∈ (p₂.1 ∪ p₂.2) ∩ V ↔ a ∈ p₂.2 := by
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hV⟩
          · exact absurd (h2s h) (Finset.disjoint_right.mp hdisj hV)
          · exact h
        · intro h; exact ⟨Or.inr h, h2t h⟩
      rw [← ha1, ← ha2, heq]
    exact Prod.ext h1 h2
  · intro W hW
    have hWf := Finset.mem_filter.mp (Finset.mem_coe.mp hW)
    rcases Finset.mem_powersetCard.mp hWf.1 with ⟨hWsub, hWcard⟩
    have hWU : (W ∩ U).card = x := hWf.2
    have hWdisj : Disjoint (W ∩ U) (W ∩ V) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
    have hWunion : (W ∩ U) ∪ (W ∩ V) = W := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hWsub]
    have hWV : (W ∩ V).card = r - x := by
      have htot := Finset.card_union_of_disjoint hWdisj
      rw [hWunion, hWcard, hWU] at htot
      omega
    refine ⟨(W ∩ U, W ∩ V), Finset.mem_coe.mpr (Finset.mem_product.mpr ?_), ?_⟩
    · exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hWU⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hWV⟩⟩
    · exact hWunion
  · intro _ _; rfl

/-- Closed-form identical-task `obsProb` for `Y ⊆ A` given effort `S`. -/
lemma obsProb_identical_split {m : ℕ} (P : IdenticalParams) (S A Y : Finset (Fin m))
    (hY : Y ⊆ A) :
    (P.toMultitask m).obsProb S A Y =
      P.p ^ (Y ∩ (A ∩ S)).card * (1 - P.p) ^ ((A ∩ S).card - (Y ∩ (A ∩ S)).card) *
      (P.q ^ (Y ∩ (A \ S)).card * (1 - P.q) ^ ((A \ S).card - (Y ∩ (A \ S)).card)) := by
  have hsplit : (A ∩ S) ∪ (A \ S) = A := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (A ∩ S) (A \ S) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hY1 : Y ∩ (A ∩ S) ⊆ A ∩ S := Finset.inter_subset_right
  have hY2 : Y ∩ (A \ S) ⊆ A \ S := Finset.inter_subset_right
  have hYeq : (Y ∩ (A ∩ S)) ∪ (Y ∩ (A \ S)) = Y := by
    rw [← Finset.inter_union_distrib_left, hsplit, Finset.inter_eq_left.mpr hY]
  have hprod_const : ∀ (U W : Finset (Fin m)) (r : ℝ), W ⊆ U →
      (∏ i ∈ U, (if i ∈ W then r else 1 - r)) = r ^ W.card * (1 - r) ^ (U.card - W.card) := by
    intro U W r hWU
    have hdisjW : Disjoint W (U \ W) := Finset.disjoint_sdiff
    have hunionW : W ∪ (U \ W) = U := Finset.union_sdiff_of_subset hWU
    have hcardW : (U \ W).card = U.card - W.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWU]
    conv_lhs => rw [← hunionW]
    rw [Finset.prod_union hdisjW]
    have h1 : ∏ i ∈ W, (if i ∈ W then r else 1 - r) = r ^ W.card := by
      calc
        ∏ i ∈ W, (if i ∈ W then r else 1 - r) = ∏ _i ∈ W, r :=
          Finset.prod_congr rfl fun i hi => by simp [hi]
        _ = r ^ W.card := Finset.prod_const r
    have h2 : ∏ i ∈ U \ W, (if i ∈ W then r else 1 - r) = (1 - r) ^ (U.card - W.card) := by
      calc
        ∏ i ∈ U \ W, (if i ∈ W then r else 1 - r) = ∏ _i ∈ U \ W, (1 - r) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        _ = (1 - r) ^ (U \ W).card := Finset.prod_const (1 - r)
        _ = (1 - r) ^ (U.card - W.card) := by rw [hcardW]
    rw [h1, h2]
  conv_lhs => rw [← hsplit, ← hYeq]
  rw [obsProb_union_disjoint _ S _ _ _ _ hdisj hY1 hY2]
  congr 1
  · unfold MultitaskInstance.obsProb MultitaskInstance.succProb IdenticalParams.toMultitask
    have hcongr :
        ∏ i ∈ A ∩ S, (if i ∈ Y ∩ (A ∩ S) then (if i ∈ S then P.p else P.q) else 1 - if i ∈ S then P.p else P.q) =
        ∏ i ∈ A ∩ S, (if i ∈ Y ∩ (A ∩ S) then P.p else 1 - P.p) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_inter.mp hi).2]
    rw [hcongr]
    exact hprod_const (A ∩ S) (Y ∩ (A ∩ S)) P.p hY1
  · unfold MultitaskInstance.obsProb MultitaskInstance.succProb IdenticalParams.toMultitask
    have hcongr :
        ∏ i ∈ A \ S, (if i ∈ Y ∩ (A \ S) then (if i ∈ S then P.p else P.q) else 1 - if i ∈ S then P.p else P.q) =
        ∏ i ∈ A \ S, (if i ∈ Y ∩ (A \ S) then P.q else 1 - P.q) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_sdiff.mp hi).2]
    rw [hcongr]
    exact hprod_const (A \ S) (Y ∩ (A \ S)) P.q hY2

/-- Fixed `S`, fixed `A` (`|A| = k`): probability of observing `|Y| = s` equals `binomConvPMF`. -/
lemma sum_powersetCard_obsProb_identical {m k : ℕ} (P : IdenticalParams)
    (S A : Finset (Fin m)) (hA : A.card = k) (s : ℕ) :
    ∑ Y ∈ A.powersetCard s, (P.toMultitask m).obsProb S A Y =
      binomConvPMF (A ∩ S).card (k - (A ∩ S).card) P.p P.q s := by
  have hsplit : (A ∩ S) ∪ (A \ S) = A := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (A ∩ S) (A \ S) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard_diff : (A \ S).card = k - (A ∩ S).card := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hsplit, hA] at htot
    omega
  conv_lhs => rw [← hsplit]
  rw [sum_powersetCard_union_disjoint (A ∩ S) (A \ S) hdisj s]
  unfold binomConvPMF
  refine Finset.sum_congr rfl fun x _ => ?_
  have hinner :
      ∑ W₁ ∈ (A ∩ S).powersetCard x, ∑ W₂ ∈ (A \ S).powersetCard (s - x),
        (P.toMultitask m).obsProb S ((A ∩ S) ∪ (A \ S)) (W₁ ∪ W₂) =
      ∑ _W₁ ∈ (A ∩ S).powersetCard x, ∑ _W₂ ∈ (A \ S).powersetCard (s - x),
        (P.p ^ x * (1 - P.p) ^ ((A ∩ S).card - x)) *
          (P.q ^ (s - x) * (1 - P.q) ^ ((k - (A ∩ S).card) - (s - x))) := by
    refine Finset.sum_congr rfl fun W₁ hW₁ => Finset.sum_congr rfl fun W₂ hW₂ => ?_
    rcases Finset.mem_powersetCard.mp hW₁ with ⟨h1s, h1c⟩
    rcases Finset.mem_powersetCard.mp hW₂ with ⟨h2s, h2c⟩
    have hWsub : W₁ ∪ W₂ ⊆ A := by rw [← hsplit]; exact Finset.union_subset_union h1s h2s
    rw [hsplit, obsProb_identical_split P S A (W₁ ∪ W₂) hWsub]
    have hi1 : (W₁ ∪ W₂) ∩ (A ∩ S) = W₁ := by
      ext i
      constructor
      · intro hi
        rcases Finset.mem_inter.mp hi with ⟨hU, hAS⟩
        rcases Finset.mem_union.mp hU with h | h
        · exact h
        · exact absurd (h2s h) (Finset.disjoint_left.mp hdisj hAS)
      · intro h; exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl h), h1s h⟩
    have hi2 : (W₁ ∪ W₂) ∩ (A \ S) = W₂ := by
      ext i
      constructor
      · intro hi
        rcases Finset.mem_inter.mp hi with ⟨hU, hAS⟩
        rcases Finset.mem_union.mp hU with h | h
        · exact absurd (h1s h) (Finset.disjoint_right.mp hdisj hAS)
        · exact h
      · intro h; exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr h), h2s h⟩
    rw [hi1, hi2, h1c, h2c, hcard_diff]
  rw [hinner]
  simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hcard_diff]
  unfold binomPMF
  ring

/-- Expected payment of any uniform-`k` count-dependent transfer function `v(|Y|)` under effort `S`. -/
lemma uniformK_count_expectedPay {m k : ℕ} (hkm : k ≤ m) (P : IdenticalParams)
    (S : Finset (Fin m)) (v : ℕ → ℝ) :
    ((1 : ℝ) / (Nat.choose m k : ℝ)) *
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * v Y.card =
      ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k S.card P.p P.q s * v s := by
  have hbycard : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * v Y.card =
      ∑ s ∈ Finset.range (k + 1), binomConvPMF (A ∩ S).card (k - (A ∩ S).card) P.p P.q s * v s := by
    intro A hA
    have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hfib :
        ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * v Y.card =
        ∑ s ∈ Finset.range (k + 1),
          ∑ Y ∈ A.powerset.filter (fun Y => Y.card = s), (P.toMultitask m).obsProb S A Y * v Y.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
      intro Y hY
      have hle : Y.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hY)
      exact Finset.mem_range.mpr (by omega)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfeq : A.powerset.filter (fun Y => Y.card = s) = A.powersetCard s := by
      ext Y; simp [Finset.mem_powersetCard]
    rw [hfeq]
    calc
      ∑ Y ∈ A.powersetCard s, (P.toMultitask m).obsProb S A Y * v Y.card
          = ∑ Y ∈ A.powersetCard s, (P.toMultitask m).obsProb S A Y * v s :=
            Finset.sum_congr rfl fun Y hY => by rw [(Finset.mem_powersetCard.mp hY).2]
      _ = (∑ Y ∈ A.powersetCard s, (P.toMultitask m).obsProb S A Y) * v s := by
            rw [← Finset.sum_mul]
      _ = binomConvPMF (A ∩ S).card (k - (A ∩ S).card) P.p P.q s * v s := by
            rw [sum_powersetCard_obsProb_identical P S A hAc s]
  rw [Finset.sum_congr rfl hbycard, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul]
  have huniv : S ∪ (Finset.univ \ S) = (Finset.univ : Finset (Fin m)) := by
    ext x; simp
  have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
  have hcard_comp : (Finset.univ \ S).card = m - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
  have hsumA :
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        binomConvPMF (A ∩ S).card (k - (A ∩ S).card) P.p P.q s =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose S.card j * Nat.choose (m - S.card) (k - j) : ℕ) : ℝ) *
          binomConvPMF j (k - j) P.p P.q s := by
    rw [← huniv, sum_powersetCard_union_disjoint S (Finset.univ \ S) hdisj k]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner :
        ∑ A₁ ∈ S.powersetCard j, ∑ A₂ ∈ (Finset.univ \ S).powersetCard (k - j),
          binomConvPMF ((A₁ ∪ A₂) ∩ S).card (k - ((A₁ ∪ A₂) ∩ S).card) P.p P.q s =
        ∑ _A₁ ∈ S.powersetCard j, ∑ _A₂ ∈ (Finset.univ \ S).powersetCard (k - j),
          binomConvPMF j (k - j) P.p P.q s := by
      refine Finset.sum_congr rfl fun A₁ hA₁ => Finset.sum_congr rfl fun A₂ hA₂ => ?_
      rcases Finset.mem_powersetCard.mp hA₁ with ⟨h1s, h1c⟩
      rcases Finset.mem_powersetCard.mp hA₂ with ⟨h2s, _⟩
      have hi : (A₁ ∪ A₂) ∩ S = A₁ := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hS⟩
          · exact h
          · exact absurd (h2s h) (Finset.disjoint_left.mp hdisj hS)
        · intro h; exact ⟨Or.inl h, h1s h⟩
      rw [hi, h1c]
    rw [hinner]
    simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hcard_comp, Nat.cast_mul]
    ring
  rw [hsumA]
  unfold hyperBinomPMF
  have _ := hkm
  ring

/-- Expected payment of any randomized threshold contract `(s, α)` at budget `B` under effort `S`. -/
theorem thresholdContract_expectedPay {m k s : ℕ} {P : IdenticalParams} {B α : ℝ}
    {C : NonAdaptiveContract m} (hkm : k ≤ m)
    (hT : IsThresholdContract k B s α C) (S : Finset (Fin m)) :
    C.expectedPay (P.toMultitask m) S =
      B * (α * hyperBinomTail m k S.card P.p P.q s +
        (1 - α) * hyperBinomTail m k S.card P.p P.q (s + 1)) := by
  rcases hT with ⟨hsk, _, _, hμ, ht⟩
  unfold NonAdaptiveContract.expectedPay
  set v : ℕ → ℝ := fun r => if s < r then B else if r = s then α * B else 0
  have hsum :
      ∑ A : Finset (Fin m), C.μ A * ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * C.t A Y =
      ((1 : ℝ) / (Nat.choose m k : ℝ)) *
        ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          ∑ Y ∈ A.powerset, (P.toMultitask m).obsProb S A Y * v Y.card := by
    rw [Finset.mul_sum]
    have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = k) =
        (Finset.univ : Finset (Fin m)).powersetCard k := by
      ext A; simp [Finset.mem_powersetCard]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hμ A]
    by_cases hAc : A.card = k
    · simp only [hAc, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hAF : A ∈ uniformAuditFamily m k := by
        unfold uniformAuditFamily; simp [hAc]
      rw [ht A hAF hAc Y hY]
    · simp [hAc]
  rw [hsum, uniformK_count_expectedPay hkm P S v]
  have htail_split :
      hyperBinomTail m k S.card P.p P.q s =
        hyperBinomPMF m k S.card P.p P.q s + hyperBinomTail m k S.card P.p P.q (s + 1) := by
    unfold hyperBinomTail
    have hIcc : Finset.Icc s k = insert s (Finset.Icc (s + 1) k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : s ∉ Finset.Icc (s + 1) k := by simp
    rw [hIcc, Finset.sum_insert hnot]
  have hRHS :
      B * (α * hyperBinomTail m k S.card P.p P.q s +
        (1 - α) * hyperBinomTail m k S.card P.p P.q (s + 1)) =
      (α * B) * hyperBinomPMF m k S.card P.p P.q s +
        B * hyperBinomTail m k S.card P.p P.q (s + 1) := by
    rw [htail_split]; ring
  rw [hRHS]
  have hLHS :
      ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k S.card P.p P.q r * v r =
      (∑ r ∈ Finset.range (k + 1), if r = s then hyperBinomPMF m k S.card P.p P.q r * (α * B) else 0) +
      (∑ r ∈ Finset.range (k + 1), if s < r then hyperBinomPMF m k S.card P.p P.q r * B else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [v]
    by_cases h1 : s < r
    · have h2 : r ≠ s := by omega
      simp [h1, h2]
    · by_cases h2 : r = s
      · simp [h2]
      · simp [h2]
  rw [hLHS]
  have hsmem : s ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have h1 : (∑ r ∈ Finset.range (k + 1),
      if r = s then hyperBinomPMF m k S.card P.p P.q r * (α * B) else 0) =
      (α * B) * hyperBinomPMF m k S.card P.p P.q s := by
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) s]
    simp only [hsmem, ↓reduceIte]; ring
  have h2 : (∑ r ∈ Finset.range (k + 1),
      if s < r then hyperBinomPMF m k S.card P.p P.q r * B else 0) =
      B * hyperBinomTail m k S.card P.p P.q (s + 1) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (k + 1)).filter (fun r => s < r) = Finset.Icc (s + 1) k := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt, ← Finset.sum_mul]
    unfold hyperBinomTail; ring
  rw [h1, h2]

/-- Averaging `obsProb S A Y` over all effort subsets `S` of size `ell` depends only on `|Y|`. -/
lemma sum_powersetCard_obsProb_avgS {m k ell : ℕ} (hkm : k ≤ m) (hell : ell ≤ m)
    (P : IdenticalParams) (A Y : Finset (Fin m)) (hA : A.card = k) (hY : Y ⊆ A) :
    ((Nat.choose k Y.card : ℝ) / (Nat.choose m ell : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell, (P.toMultitask m).obsProb S A Y =
    hyperBinomPMF m k ell P.p P.q Y.card := by
  set s := Y.card
  have hsk : s ≤ k := by rw [← hA]; exact Finset.card_le_card hY
  have huniv : A ∪ (Finset.univ \ A) = (Finset.univ : Finset (Fin m)) := by
    ext x; simp
  have hdisjA : Disjoint A (Finset.univ \ A) := Finset.disjoint_sdiff
  have hcard_comp : (Finset.univ \ A).card = m - k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, hA]
  have hstep1 :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell, (P.toMultitask m).obsProb S A Y =
      ∑ j ∈ Finset.range (ell + 1),
        (Nat.choose (m - k) (ell - j) : ℝ) *
          ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y := by
    rw [← huniv, sum_powersetCard_union_disjoint A (Finset.univ \ A) hdisjA ell]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner :
        ∑ S₁ ∈ A.powersetCard j, ∑ S₂ ∈ (Finset.univ \ A).powersetCard (ell - j),
          (P.toMultitask m).obsProb (S₁ ∪ S₂) A Y =
        ∑ S₁ ∈ A.powersetCard j,
          (Nat.choose (m - k) (ell - j) : ℝ) * (P.toMultitask m).obsProb S₁ A Y := by
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      have hconst :
          ∑ S₂ ∈ (Finset.univ \ A).powersetCard (ell - j),
            (P.toMultitask m).obsProb (S₁ ∪ S₂) A Y =
          ∑ _S₂ ∈ (Finset.univ \ A).powersetCard (ell - j),
            (P.toMultitask m).obsProb S₁ A Y := by
        refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
        have hS2s := (Finset.mem_powersetCard.mp hS₂).1
        unfold MultitaskInstance.obsProb MultitaskInstance.succProb
        refine Finset.prod_congr rfl fun i hi => ?_
        have hnotS2 : i ∉ S₂ := fun h => (Finset.mem_sdiff.mp (hS2s h)).2 hi
        simp [Finset.mem_union, hnotS2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hcard_comp]
    rw [hinner, ← Finset.mul_sum]
  have hstep2 : ∀ j ≤ k,
      (Nat.choose k s : ℝ) * ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y =
      (Nat.choose k j : ℝ) * binomConvPMF j (k - j) P.p P.q s := by
    intro j hjk
    have hAY : Y ∪ (A \ Y) = A := Finset.union_sdiff_of_subset hY
    have hdisjY : Disjoint Y (A \ Y) := Finset.disjoint_sdiff
    have hcard_AY : (A \ Y).card = k - s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hY, hA]
    have hsumS1 :
        ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y =
        ∑ x ∈ Finset.range (j + 1),
          (Nat.choose s x : ℝ) * (Nat.choose (k - s) (j - x) : ℝ) *
            (P.p ^ x * (1 - P.p) ^ (j - x) * (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x)))) := by
      rw [show A.powersetCard j = (Y ∪ (A \ Y)).powersetCard j by rw [hAY]]
      rw [sum_powersetCard_union_disjoint Y (A \ Y) hdisjY j]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxj : x ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hinner :
          ∑ T₁ ∈ Y.powersetCard x, ∑ T₂ ∈ (A \ Y).powersetCard (j - x),
            (P.toMultitask m).obsProb (T₁ ∪ T₂) A Y =
          ∑ _T₁ ∈ Y.powersetCard x, ∑ _T₂ ∈ (A \ Y).powersetCard (j - x),
            (P.p ^ x * (1 - P.p) ^ (j - x) *
              (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x)))) := by
        refine Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => ?_
        rcases Finset.mem_powersetCard.mp hT₁ with ⟨h1s, h1c⟩
        rcases Finset.mem_powersetCard.mp hT₂ with ⟨h2s, h2c⟩
        have hTdisj : Disjoint T₁ T₂ := Disjoint.mono h1s h2s hdisjY
        have hTsub : T₁ ∪ T₂ ⊆ A := by rw [← hAY]; exact Finset.union_subset_union h1s h2s
        have hAT : A ∩ (T₁ ∪ T₂) = T₁ ∪ T₂ := Finset.inter_eq_right.mpr hTsub
        have hTcard : (T₁ ∪ T₂).card = j := by
          rw [Finset.card_union_of_disjoint hTdisj, h1c, h2c]; omega
        have hYT : Y ∩ (T₁ ∪ T₂) = T₁ := by
          ext i
          constructor
          · intro hi
            rcases Finset.mem_inter.mp hi with ⟨hYi, hUi⟩
            rcases Finset.mem_union.mp hUi with h | h
            · exact h
            · exact absurd (h2s h) (Finset.disjoint_left.mp hdisjY hYi)
          · intro h; exact Finset.mem_inter.mpr ⟨h1s h, Finset.mem_union.mpr (Or.inl h)⟩
        have hYdiff : Y ∩ (A \ (T₁ ∪ T₂)) = Y \ T₁ := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
          constructor
          · rintro ⟨hYi, _, hnot1, _⟩; exact ⟨hYi, hnot1⟩
          · rintro ⟨hYi, hnot1⟩
            have hnot2 : i ∉ T₂ := fun h => absurd (h2s h) (Finset.disjoint_left.mp hdisjY hYi)
            exact ⟨hYi, hY hYi, hnot1, hnot2⟩
        have hYdiff_card : (Y \ T₁).card = s - x := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1s, h1c]
        have hAdiff_card : (A \ (T₁ ∪ T₂)).card = k - j := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hA, hTcard]
        rw [obsProb_identical_split P (T₁ ∪ T₂) A Y hY, hAT, hYT, hYdiff,
            h1c, hTcard, hYdiff_card, hAdiff_card]
      rw [hinner]
      simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hcard_AY]
      ring
    rw [hsumS1, Finset.mul_sum]
    unfold binomConvPMF
    rw [Finset.mul_sum]
    have htrim1 :
        ∑ x ∈ Finset.range (j + 1),
          (Nat.choose k s : ℝ) * ((Nat.choose s x : ℝ) * (Nat.choose (k - s) (j - x) : ℝ) *
            (P.p ^ x * (1 - P.p) ^ (j - x) * (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x))))) =
        ∑ x ∈ Finset.range (min j s + 1),
          (Nat.choose k s : ℝ) * ((Nat.choose s x : ℝ) * (Nat.choose (k - s) (j - x) : ℝ) *
            (P.p ^ x * (1 - P.p) ^ (j - x) * (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x))))) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun x hx hnot => ?_
      have hxlt : x ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hxs : s < x := by
        simp only [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hxs]; simp
    have htrim2 :
        ∑ x ∈ Finset.range (s + 1),
          (Nat.choose k j : ℝ) * (binomPMF j P.p x * binomPMF (k - j) P.q (s - x)) =
        ∑ x ∈ Finset.range (min j s + 1),
          (Nat.choose k j : ℝ) * (binomPMF j P.p x * binomPMF (k - j) P.q (s - x)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun x hx hnot => ?_
      have hxlt : x ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hxj : j < x := by
        simp only [Finset.mem_range] at hnot; omega
      rw [binomPMF_eq_zero_gt j P.p hxj]; simp
    rw [htrim1, htrim2]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxmin : x ≤ min j s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hxs : x ≤ s := le_trans hxmin (min_le_right j s)
    have hxj : x ≤ j := le_trans hxmin (min_le_left j s)
    have hsym := choose_triple_symm k s j x hsk hjk hxs hxj
    have hsymR :
        (Nat.choose k s : ℝ) * ((Nat.choose s x : ℝ) * (Nat.choose (k - s) (j - x) : ℝ)) =
        (Nat.choose k j : ℝ) * ((Nat.choose j x : ℝ) * (Nat.choose (k - j) (s - x) : ℝ)) := by
      exact_mod_cast hsym
    unfold binomPMF
    calc
      (Nat.choose k s : ℝ) * ((Nat.choose s x : ℝ) * (Nat.choose (k - s) (j - x) : ℝ) *
          (P.p ^ x * (1 - P.p) ^ (j - x) * (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x)))))
          = ((Nat.choose k s : ℝ) * ((Nat.choose s x : ℝ) * (Nat.choose (k - s) (j - x) : ℝ))) *
              (P.p ^ x * (1 - P.p) ^ (j - x) * (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x)))) := by ring
      _ = ((Nat.choose k j : ℝ) * ((Nat.choose j x : ℝ) * (Nat.choose (k - j) (s - x) : ℝ))) *
              (P.p ^ x * (1 - P.p) ^ (j - x) * (P.q ^ (s - x) * (1 - P.q) ^ ((k - j) - (s - x)))) := by rw [hsymR]
      _ = (Nat.choose k j : ℝ) *
              ((Nat.choose j x : ℝ) * P.p ^ x * (1 - P.p) ^ (j - x) *
                ((Nat.choose (k - j) (s - x) : ℝ) * P.q ^ (s - x) * (1 - P.q) ^ (k - j - (s - x)))) := by ring
  have hcmk_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hcmell_pos : (0 : ℝ) < (Nat.choose m ell : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hell)
  unfold hyperBinomPMF
  rw [hstep1]
  have hcross :
      (Nat.choose m k : ℝ) * ((Nat.choose k s : ℝ) *
        ∑ j ∈ Finset.range (ell + 1),
          (Nat.choose (m - k) (ell - j) : ℝ) *
            ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y) =
      (Nat.choose m ell : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
            binomConvPMF j (k - j) P.p P.q s := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have htrimL :
        ∑ j ∈ Finset.range (ell + 1),
          (Nat.choose m k : ℝ) * ((Nat.choose k s : ℝ) *
            ((Nat.choose (m - k) (ell - j) : ℝ) *
              ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y)) =
        ∑ j ∈ Finset.range (min ell k + 1),
          (Nat.choose m k : ℝ) * ((Nat.choose k s : ℝ) *
            ((Nat.choose (m - k) (ell - j) : ℝ) *
              ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      have hjell : j ≤ ell := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjk : k < j := by
        simp only [Finset.mem_range] at hnot; omega
      have hempty : A.powersetCard j = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [hA]; exact hjk)
      rw [hempty]; simp
    have htrimR :
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose m ell : ℝ) *
            (((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
              binomConvPMF j (k - j) P.p P.q s) =
        ∑ j ∈ Finset.range (min ell k + 1),
          (Nat.choose m ell : ℝ) *
            (((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
              binomConvPMF j (k - j) P.p P.q s) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjell : ell < j := by
        simp only [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hjell]; simp
    rw [htrimL, htrimR]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjmin : j ≤ min ell k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j ≤ k := le_trans hjmin (min_le_right ell k)
    have hjell : j ≤ ell := le_trans hjmin (min_le_left ell k)
    have hsym := choose_triple_symm m k ell j hkm hell hjk hjell
    have hsymR :
        (Nat.choose m k : ℝ) * ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (ell - j) : ℝ)) =
        (Nat.choose m ell : ℝ) * ((Nat.choose ell j : ℝ) * (Nat.choose (m - ell) (k - j) : ℝ)) := by
      exact_mod_cast hsym
    have hs2 := hstep2 j hjk
    calc
      (Nat.choose m k : ℝ) * ((Nat.choose k s : ℝ) *
          ((Nat.choose (m - k) (ell - j) : ℝ) *
            ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y))
          = (Nat.choose m k : ℝ) * (Nat.choose (m - k) (ell - j) : ℝ) *
              ((Nat.choose k s : ℝ) * ∑ S₁ ∈ A.powersetCard j, (P.toMultitask m).obsProb S₁ A Y) := by ring
      _ = (Nat.choose m k : ℝ) * (Nat.choose (m - k) (ell - j) : ℝ) *
              ((Nat.choose k j : ℝ) * binomConvPMF j (k - j) P.p P.q s) := by rw [hs2]
      _ = ((Nat.choose m k : ℝ) * ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (ell - j) : ℝ))) *
              binomConvPMF j (k - j) P.p P.q s := by ring
      _ = ((Nat.choose m ell : ℝ) * ((Nat.choose ell j : ℝ) * (Nat.choose (m - ell) (k - j) : ℝ))) *
              binomConvPMF j (k - j) P.p P.q s := by rw [hsymR]
      _ = (Nat.choose m ell : ℝ) *
              (((Nat.choose ell j * Nat.choose (m - ell) (k - j) : ℕ) : ℝ) *
                binomConvPMF j (k - j) P.p P.q s) := by push_cast; ring
  have hmk_ne : (Nat.choose m k : ℝ) ≠ 0 := ne_of_gt hcmk_pos
  have hmell_ne : (Nat.choose m ell : ℝ) ≠ 0 := ne_of_gt hcmell_pos
  field_simp [hmk_ne, hmell_ne]
  linarith

/-- **Main Theorem 3 (3a-ii):** Randomized `k`-audit threshold optimality (`Min-Budget` &
    `Budgeted Min-Pay`) for all `1 ≤ k ≤ m` and identical tasks (including `p = 1`). -/
theorem threshold_optimality_3a {m k : ℕ} {P : IdenticalParams} {B : ℝ}
    {C : NonAdaptiveContract m} (hP : P.Valid) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hB0 : 0 ≤ B)
    (hCvalid : C.Valid (uniformAuditFamily m k))
    (hCbdd : C.BoundedBy (uniformAuditFamily m k) B)
    (hCIC : C.ImplementsFullEffort (P.toMultitask m)) :
    ∃ (s : ℕ) (α : ℝ) (C' : NonAdaptiveContract m),
      C'.Valid (uniformAuditFamily m k) ∧
      IsThresholdContract k B s α C' ∧
      C'.BoundedBy (uniformAuditFamily m k) B ∧
      C'.ImplementsFullEffort (P.toMultitask m) ∧
      C'.expectedPay (P.toMultitask m) Finset.univ ≤ C.expectedPay (P.toMultitask m) Finset.univ := by
  classical
  have hIvalid : (P.toMultitask m).Valid :=
    ⟨fun _ => hP.1, fun _ => hP.2.1, fun _ => hP.2.2.1, fun _ => hP.2.2.2⟩
  have hp0 : 0 ≤ P.p := le_of_lt (lt_of_le_of_lt hP.2.1 hP.2.2.1)
  have hp_pos : 0 < P.p := lt_of_le_of_lt hP.2.1 hP.2.2.1
  have hp1 : P.p ≤ 1 := hP.2.2.2
  have hq0 : 0 ≤ P.q := hP.2.1
  have hqp : P.q ≤ P.p := le_of_lt hP.2.2.1
  have hq1 : P.q ≤ 1 := le_trans hqp hp1
  set F := uniformAuditFamily m k
  -- Step 1: Pad every A ∈ F to a k-subset padA A ⊇ A, average over |Y'| = s, then weight by C.μ
  have hpad_ex : ∀ A : Finset (Fin m), A ∈ F → ∃ A' : Finset (Fin m), A ⊆ A' ∧ A'.card = k := by
    intro A hA
    have hAc : A.card ≤ k := (Finset.mem_filter.mp hA).2
    have hkm' : k ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact hkm
    exact Finset.exists_superset_card_eq hAc hkm'
  let padA : Finset (Fin m) → Finset (Fin m) := fun A =>
    if h : A ∈ F then Classical.choose (hpad_ex A h) else ∅
  have hpad_sub : ∀ A (h : A ∈ F), A ⊆ padA A := fun A h => by
    simp only [padA, h, ↓reduceDIte]; exact (Classical.choose_spec (hpad_ex A h)).1
  have hpad_card : ∀ A (h : A ∈ F), (padA A).card = k := fun A h => by
    simp only [padA, h, ↓reduceDIte]; exact (Classical.choose_spec (hpad_ex A h)).2
  let avgA : Finset (Fin m) → ℕ → ℝ := fun A s =>
    ((1 : ℝ) / (Nat.choose k s : ℝ)) *
      ∑ Y' ∈ (padA A).powersetCard s, C.t A (Y' ∩ A)
  let u : ℕ → ℝ := fun s => ∑ A ∈ F, C.μ A * avgA A s
  have hu_bounds : ∀ s ≤ k, 0 ≤ u s ∧ u s ≤ B := by
    intro s hsk
    have hcks : (0 : ℝ) < (Nat.choose k s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsk)
    have havg_bounds : ∀ A ∈ F, 0 ≤ avgA A s ∧ avgA A s ≤ B := by
      intro A hA
      have hcard_s : ((padA A).powersetCard s).card = Nat.choose k s := by
        rw [Finset.card_powersetCard, hpad_card A hA]
      have hlow : 0 ≤ ∑ Y' ∈ (padA A).powersetCard s, C.t A (Y' ∩ A) :=
        Finset.sum_nonneg fun Y' _ =>
          hCvalid.2.2.2 A hA (Y' ∩ A) (Finset.mem_powerset.mpr Finset.inter_subset_right)
      have hhigh : ∑ Y' ∈ (padA A).powersetCard s, C.t A (Y' ∩ A) ≤ (Nat.choose k s : ℝ) * B := by
        calc
          ∑ Y' ∈ (padA A).powersetCard s, C.t A (Y' ∩ A)
              ≤ ∑ _Y' ∈ (padA A).powersetCard s, B :=
                Finset.sum_le_sum fun Y' _ =>
                  hCbdd A hA (Y' ∩ A) (Finset.mem_powerset.mpr Finset.inter_subset_right)
          _ = (Nat.choose k s : ℝ) * B := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_s]
      refine ⟨mul_nonneg (by positivity) hlow, ?_⟩
      calc
        avgA A s ≤ ((1 : ℝ) / (Nat.choose k s : ℝ)) * ((Nat.choose k s : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hhigh (by positivity)
        _ = B := by field_simp [ne_of_gt hcks]
    constructor
    · exact Finset.sum_nonneg fun A hA => mul_nonneg (hCvalid.1 A) (havg_bounds A hA).1
    · calc
        u s ≤ ∑ A ∈ F, C.μ A * B :=
          Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (havg_bounds A hA).2 (hCvalid.1 A)
        _ = (∑ A ∈ F, C.μ A) * B := by rw [← Finset.sum_mul]
        _ = B := by rw [hCvalid.2.2.1, one_mul]
  -- Step 2: Symmetrization identity for every ell ≤ m
  have hsym_avg : ∀ ell ≤ m,
      ((1 : ℝ) / (Nat.choose m ell : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell, C.expectedPay (P.toMultitask m) S =
      ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k ell P.p P.q s * u s := by
    intro ell hell
    have hcmell : (Nat.choose m ell : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hell))
    have hrew :
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell, C.expectedPay (P.toMultitask m) S =
        ∑ A ∈ F, C.μ A *
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
            ∑ Y' ∈ (padA A).powerset, (P.toMultitask m).obsProb S (padA A) Y' * C.t A (Y' ∩ A) := by
      have h1 :
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell, C.expectedPay (P.toMultitask m) S =
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
            ∑ A ∈ F, C.μ A *
              ∑ Y' ∈ (padA A).powerset, (P.toMultitask m).obsProb S (padA A) Y' * C.t A (Y' ∩ A) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [nonAdaptive_expectedPay_eq_sum_F (P.toMultitask m) S hCvalid]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [sum_powerset_pad (P.toMultitask m) S A (padA A) (hpad_sub A hA) (C.t A)]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => by rw [← Finset.mul_sum]
    rw [hrew, Finset.mul_sum]
    have hperA : ∀ A ∈ F,
        ((1 : ℝ) / (Nat.choose m ell : ℝ)) * (C.μ A *
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
            ∑ Y' ∈ (padA A).powerset, (P.toMultitask m).obsProb S (padA A) Y' * C.t A (Y' ∩ A)) =
        ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k ell P.p P.q s * (C.μ A * avgA A s) := by
      intro A hA
      have hAc : (padA A).card = k := hpad_card A hA
      rw [Finset.sum_comm]
      have hfib :
          ∑ Y' ∈ (padA A).powerset, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
            (P.toMultitask m).obsProb S (padA A) Y' * C.t A (Y' ∩ A) =
          ∑ s ∈ Finset.range (k + 1), ∑ Y' ∈ (padA A).powersetCard s,
            (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
              (P.toMultitask m).obsProb S (padA A) Y') * C.t A (Y' ∩ A) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hfeq : (padA A).powerset.filter (fun Y' => Y'.card = s) = (padA A).powersetCard s := by
            ext Y'; simp [Finset.mem_powersetCard]
          rw [hfeq]
          refine Finset.sum_congr rfl fun Y' _ => by rw [← Finset.sum_mul]
        · intro Y' hY'
          have hle : Y'.card ≤ (padA A).card := Finset.card_le_card (Finset.mem_powerset.mp hY')
          exact Finset.mem_range.mpr (by omega)
      rw [hfib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hcks_ne : (Nat.choose k s : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hsk))
      have hterm : ∀ Y' ∈ (padA A).powersetCard s,
          ((1 : ℝ) / (Nat.choose m ell : ℝ)) * (C.μ A *
            ((∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
              (P.toMultitask m).obsProb S (padA A) Y') * C.t A (Y' ∩ A))) =
          hyperBinomPMF m k ell P.p P.q s * (C.μ A * (((1 : ℝ) / (Nat.choose k s : ℝ)) * C.t A (Y' ∩ A))) := by
        intro Y' hY'
        rcases Finset.mem_powersetCard.mp hY' with ⟨hY'sub, hY'card⟩
        have havgS := sum_powersetCard_obsProb_avgS hkm hell P (padA A) Y' hAc hY'sub
        rw [hY'card] at havgS
        rw [← havgS]
        field_simp [hcks_ne, hcmell]
      rw [Finset.mul_sum, Finset.mul_sum]
      calc
        ∑ Y' ∈ (padA A).powersetCard s,
            ((1 : ℝ) / (Nat.choose m ell : ℝ)) * (C.μ A *
              ((∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
                (P.toMultitask m).obsProb S (padA A) Y') * C.t A (Y' ∩ A)))
            = ∑ Y' ∈ (padA A).powersetCard s,
                hyperBinomPMF m k ell P.p P.q s *
                  (C.μ A * (((1 : ℝ) / (Nat.choose k s : ℝ)) * C.t A (Y' ∩ A))) :=
              Finset.sum_congr rfl hterm
        _ = hyperBinomPMF m k ell P.p P.q s * (C.μ A * avgA A s) := by
              simp only [avgA, Finset.mul_sum]
    rw [Finset.sum_congr rfl hperA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
  -- At ell = m, univ.powersetCard m = {univ}, so E = ∑ P_m(s) u(s) = C.expectedPay I univ
  set E : ℝ := C.expectedPay (P.toMultitask m) Finset.univ
  have hE_eq : E = ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k m P.p P.q s * u s := by
    have hm := hsym_avg m (le_refl m)
    have hpc : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hSc
        exact Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hSc)
      · rintro rfl; rw [Finset.card_univ, Fintype.card_fin]
    rw [hpc, Nat.choose_self, Finset.sum_singleton] at hm
    simpa [E] using hm
  have hE_pos : 0 < E := by
    have hic0 := hCIC ∅
    have hshirk0 : (P.toMultitask m).shirkCost ∅ = (m : ℝ) * P.c := by
      unfold MultitaskInstance.shirkCost IdenticalParams.toMultitask
      simp [Finset.sum_const, Fintype.card_fin]
    have hpay0_nn : 0 ≤ C.expectedPay (P.toMultitask m) ∅ := by
      rw [nonAdaptive_expectedPay_eq_sum_F (P.toMultitask m) ∅ hCvalid]
      exact Finset.sum_nonneg fun A hA => mul_nonneg (hCvalid.1 A) <|
        Finset.sum_nonneg fun Y hY =>
          mul_nonneg (obsProb_nonneg hIvalid ∅ A Y) (hCvalid.2.2.2 A hA Y hY)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmc_pos : 0 < (m : ℝ) * P.c := mul_pos hm_pos hP.1
    linarith
  have hE_le_B : E ≤ B := by
    rw [hE_eq]
    calc
      ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k m P.p P.q s * u s
          ≤ ∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k m P.p P.q s * B :=
            Finset.sum_le_sum fun s hs =>
              mul_le_mul_of_nonneg_left (hu_bounds s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).2
                (hyperBinomPMF_nonneg m k m hp0 hp1 hq0 hq1 s)
      _ = (∑ s ∈ Finset.range (k + 1), hyperBinomPMF m k m P.p P.q s) * B := by rw [← Finset.sum_mul]
      _ = B := by rw [hyperBinomPMF_sum_one hkm (le_refl m) P.p P.q, one_mul]
  have hB_pos : 0 < B := lt_of_lt_of_le hE_pos hE_le_B
  -- Step 3: Select threshold (s*, α) via largest s ≤ k with E ≤ B * T_m(s) (handles p = 1 directly!)
  set Tm : ℕ → ℝ := fun s => hyperBinomTail m k m P.p P.q s
  have hTm0 : Tm 0 = 1 := by
    unfold Tm hyperBinomTail
    have hIcc : Finset.Icc 0 k = Finset.range (k + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc]
    exact hyperBinomPMF_sum_one hkm (le_refl m) P.p P.q
  have hTm_succ_k : Tm (k + 1) = 0 := by
    unfold Tm hyperBinomTail
    have hIcc : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty]
  set cand := (Finset.range (k + 1)).filter (fun s => E ≤ B * Tm s)
  have h0cand : 0 ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [hTm0, mul_one]; exact hE_le_B⟩
  set sStar := cand.max' ⟨0, h0cand⟩
  have hsStar_mem : sStar ∈ cand := Finset.max'_mem cand ⟨0, h0cand⟩
  have hsStar_le : sStar ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hsStar_mem).1)
  have hsStar_ge : E ≤ B * Tm sStar := (Finset.mem_filter.mp hsStar_mem).2
  have hsStar_succ_lt : B * Tm (sStar + 1) < E := by
    by_cases hsk : sStar = k
    · rw [hsk, hTm_succ_k, mul_zero]; exact hE_pos
    · have hnot : sStar + 1 ∉ cand := fun h => by
        have hle := Finset.le_max' cand (sStar + 1) h
        omega
      have hmemr : sStar + 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hnotle : ¬ E ≤ B * Tm (sStar + 1) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hmemr, h⟩)
      exact lt_of_not_ge hnotle
  have hTm_split : Tm sStar = hyperBinomPMF m k m P.p P.q sStar + Tm (sStar + 1) := by
    unfold Tm hyperBinomTail
    have hIcc : Finset.Icc sStar k = insert sStar (Finset.Icc (sStar + 1) k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : sStar ∉ Finset.Icc (sStar + 1) k := by simp
    rw [hIcc, Finset.sum_insert hnot]
  have hPm_star_pos : 0 < hyperBinomPMF m k m P.p P.q sStar := by
    have hmul_pos : 0 < B * hyperBinomPMF m k m P.p P.q sStar := by
      have : B * Tm sStar - B * Tm (sStar + 1) = B * hyperBinomPMF m k m P.p P.q sStar := by
        rw [hTm_split]; ring
      linarith
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hB_pos)
  set α : ℝ := (E - B * Tm (sStar + 1)) / (B * hyperBinomPMF m k m P.p P.q sStar)
  have hden_pos : 0 < B * hyperBinomPMF m k m P.p P.q sStar := mul_pos hB_pos hPm_star_pos
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden_pos)
  have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by rw [hTm_split] at hsStar_ge; linarith)
  -- Step 4: Define threshold contract C' and prove division-free TP_2 Neyman-Pearson dominance
  let C' : NonAdaptiveContract m :=
    { μ := fun A => if A.card = k then (1 : ℝ) / (Nat.choose m k : ℝ) else 0
      t := fun _ Y => if sStar < Y.card then B else if Y.card = sStar then α * B else 0 }
  have hC'_thresh : IsThresholdContract k B sStar α C' :=
    ⟨hsStar_le, hα0, hα1, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hC'_valid : C'.Valid F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A; simp only [C']; split_ifs <;> positivity
    · intro A hA
      have hne : A.card ≠ k := fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, by omega⟩)
      simp [C', hne]
    · have hfilt : F.filter (fun A => A.card = k) = (Finset.univ : Finset (Fin m)).powersetCard k := by
        ext A; simp only [F, uniformAuditFamily, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]; omega
      simp only [C']
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcmk_ne : (Nat.choose m k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hkm))
      field_simp [hcmk_ne]
    · intro A _ Y _
      simp only [C']
      split_ifs
      · exact hB0
      · exact mul_nonneg hα0 hB0
      · exact le_refl 0
  have hC'_bdd : C'.BoundedBy F B := by
    intro A _ Y _
    simp only [C']
    split_ifs
    · exact le_refl B
    · exact mul_le_of_le_one_left hB0 hα1
    · exact hB0
  set v : ℕ → ℝ := fun r => if sStar < r then B else if r = sStar then α * B else 0
  have hC'_pay : ∀ S : Finset (Fin m),
      C'.expectedPay (P.toMultitask m) S =
        ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k S.card P.p P.q r * v r := by
    intro S
    rw [thresholdContract_expectedPay hkm hC'_thresh S]
    have hts : hyperBinomTail m k S.card P.p P.q sStar =
        hyperBinomPMF m k S.card P.p P.q sStar + hyperBinomTail m k S.card P.p P.q (sStar + 1) := by
      unfold hyperBinomTail
      have hIcc : Finset.Icc sStar k = insert sStar (Finset.Icc (sStar + 1) k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have hL :
        B * (α * hyperBinomTail m k S.card P.p P.q sStar +
          (1 - α) * hyperBinomTail m k S.card P.p P.q (sStar + 1)) =
        (α * B) * hyperBinomPMF m k S.card P.p P.q sStar +
          B * hyperBinomTail m k S.card P.p P.q (sStar + 1) := by
      rw [hts]; ring
    rw [hL]
    have hsplit_v :
        ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k S.card P.p P.q r * v r =
        (∑ r ∈ Finset.range (k + 1), if r = sStar then hyperBinomPMF m k S.card P.p P.q r * (α * B) else 0) +
        (∑ r ∈ Finset.range (k + 1), if sStar < r then hyperBinomPMF m k S.card P.p P.q r * B else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [v]
      by_cases h1 : sStar < r
      · have h2 : r ≠ sStar := by omega
        simp [h1, h2]
      · by_cases h2 : r = sStar
        · simp [h2]
        · simp [h2]
    rw [hsplit_v]
    have hsm : sStar ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have h1 : (∑ r ∈ Finset.range (k + 1),
        if r = sStar then hyperBinomPMF m k S.card P.p P.q r * (α * B) else 0) =
        (α * B) * hyperBinomPMF m k S.card P.p P.q sStar := by
      rw [Finset.sum_ite_eq' (Finset.range (k + 1)) sStar]
      simp only [hsm, ↓reduceIte]; ring
    have h2 : (∑ r ∈ Finset.range (k + 1),
        if sStar < r then hyperBinomPMF m k S.card P.p P.q r * B else 0) =
        B * hyperBinomTail m k S.card P.p P.q (sStar + 1) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (k + 1)).filter (fun r => sStar < r) = Finset.Icc (sStar + 1) k := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt, ← Finset.sum_mul]; unfold hyperBinomTail; ring
    rw [h1, h2]
  have hC'_univ : C'.expectedPay (P.toMultitask m) Finset.univ = E := by
    rw [thresholdContract_expectedPay hkm hC'_thresh Finset.univ]
    have hcu : (Finset.univ : Finset (Fin m)).card = m := by rw [Finset.card_univ, Fintype.card_fin]
    rw [hcu]
    change B * (α * Tm sStar + (1 - α) * Tm (sStar + 1)) = E
    rw [hTm_split]
    have hα_mul : α * (B * hyperBinomPMF m k m P.p P.q sStar) = E - B * Tm (sStar + 1) :=
      div_mul_cancel₀ _ (ne_of_gt hden_pos)
    calc
      B * (α * (hyperBinomPMF m k m P.p P.q sStar + Tm (sStar + 1)) + (1 - α) * Tm (sStar + 1))
          = α * (B * hyperBinomPMF m k m P.p P.q sStar) + B * Tm (sStar + 1) := by ring
      _ = E := by rw [hα_mul]; ring
  have hNP : ∀ ell ≤ m,
      ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k ell P.p P.q r * v r ≤
        ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k ell P.p P.q r * u r := by
    intro ell hell
    have hdiff_m :
        ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k m P.p P.q r * (v r - u r) = 0 := by
      have hcu : (Finset.univ : Finset (Fin m)).card = m := by rw [Finset.card_univ, Fintype.card_fin]
      have hv_sum := hC'_pay Finset.univ
      rw [hcu, hC'_univ] at hv_sum
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← hv_sum, ← hE_eq, sub_self]
    refine le_of_sub_nonpos ?_
    rw [← Finset.sum_sub_distrib]
    refine nonpos_of_mul_nonpos_right ?_ hPm_star_pos
    have hid :
        hyperBinomPMF m k m P.p P.q sStar *
          ∑ r ∈ Finset.range (k + 1),
            (hyperBinomPMF m k ell P.p P.q r * v r - hyperBinomPMF m k ell P.p P.q r * u r) =
        ∑ r ∈ Finset.range (k + 1),
          (hyperBinomPMF m k m P.p P.q sStar * hyperBinomPMF m k ell P.p P.q r -
            hyperBinomPMF m k ell P.p P.q sStar * hyperBinomPMF m k m P.p P.q r) *
            (v r - u r) := by
      have hzero :
          hyperBinomPMF m k ell P.p P.q sStar *
            ∑ r ∈ Finset.range (k + 1), hyperBinomPMF m k m P.p P.q r * (v r - u r) = 0 := by
        rw [hdiff_m, mul_zero]
      rw [← sub_zero (hyperBinomPMF m k m P.p P.q sStar * _), ← hzero,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hid]
    refine Finset.sum_nonpos fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases lt_trichotomy r sStar with hlt | rfl | hgt
    · have htp := hyperBinomPMF_tp2 hkm hq0 hqp hp1 hell (le_refl m) (le_of_lt hlt)
      have hv0 : v r = 0 := by simp [v, Nat.not_lt.mpr (le_of_lt hlt), ne_of_lt hlt]
      have hdiff_le : v r - u r ≤ 0 := by rw [hv0]; linarith [(hu_bounds r hrk).1]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hdiff_le
    · ring_nf; exact le_refl _
    · have htp := hyperBinomPMF_tp2 hkm hq0 hqp hp1 hell (le_refl m) (le_of_lt hgt)
      have hvB : v r = B := by simp [v, hgt]
      have hdiff_ge : 0 ≤ v r - u r := by rw [hvB]; linarith [(hu_bounds r hrk).2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hdiff_ge
  -- Step 5: Verify C'.ImplementsFullEffort
  have hC'_IC : C'.ImplementsFullEffort (P.toMultitask m) := by
    intro S
    set ell := S.card
    have hell : ell ≤ m := by
      have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
    have hshirk : (P.toMultitask m).shirkCost S = ((m - ell : ℕ) : ℝ) * P.c := by
      unfold MultitaskInstance.shirkCost IdenticalParams.toMultitask
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have havg_IC :
        ((m - ell : ℕ) : ℝ) * P.c ≤
          E - ((1 : ℝ) / (Nat.choose m ell : ℝ)) *
            ∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
              C.expectedPay (P.toMultitask m) S' := by
      have hcmell_pos : (0 : ℝ) < (Nat.choose m ell : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hell)
      have hsum_le :
          ∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
            C.expectedPay (P.toMultitask m) S' ≤
          (Nat.choose m ell : ℝ) * (E - ((m - ell : ℕ) : ℝ) * P.c) := by
        calc
          ∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
              C.expectedPay (P.toMultitask m) S'
              ≤ ∑ _S' ∈ (Finset.univ : Finset (Fin m)).powersetCard ell,
                  (E - ((m - ell : ℕ) : ℝ) * P.c) := by
                refine Finset.sum_le_sum fun S' hS' => ?_
                have hS'c : S'.card = ell := (Finset.mem_powersetCard.mp hS').2
                have hsh' : (P.toMultitask m).shirkCost S' = ((m - ell : ℕ) : ℝ) * P.c := by
                  unfold MultitaskInstance.shirkCost IdenticalParams.toMultitask
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff,
                      Finset.inter_eq_left.mpr (Finset.subset_univ S'),
                      Finset.card_univ, Fintype.card_fin, hS'c]
                linarith [hCIC S']
          _ = (Nat.choose m ell : ℝ) * (E - ((m - ell : ℕ) : ℝ) * P.c) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (Nat.choose m ell : ℝ) by positivity)
      have hsimp : ((1 : ℝ) / (Nat.choose m ell : ℝ)) *
          ((Nat.choose m ell : ℝ) * (E - ((m - ell : ℕ) : ℝ) * P.c)) =
          E - ((m - ell : ℕ) : ℝ) * P.c := by
        field_simp [ne_of_gt hcmell_pos]
      linarith
    rw [hsym_avg ell hell] at havg_IC
    rw [hshirk, hC'_univ, hC'_pay S]
    linarith [hNP ell hell]
  exact ⟨sStar, α, C', hC'_valid, hC'_thresh, hC'_bdd, hC'_IC, by rw [hC'_univ]⟩

end AuditedMultitask

end
