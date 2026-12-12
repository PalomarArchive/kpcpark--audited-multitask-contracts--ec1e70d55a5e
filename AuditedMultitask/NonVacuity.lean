module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core
public import AuditedMultitask.PoSep
public import AuditedMultitask.AdaptGap
public import AuditedMultitask.Russo
public import AuditedMultitask.PhaseMain
public import AuditedMultitask.TP2
public import AuditedMultitask.TwoConstraint
public import AuditedMultitask.Complexity

/-!
# Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## Module 9: Concrete Non-Vacuity Witnesses (`AuditedMultitask/NonVacuity.lean`)

Discharges `NonVacuitySpec` (`NV1`–`NV5`) from `AuditedMultitask/Statement.lean` using exact
rational/integer witnesses across all four headline theorems, plus supplementary concrete
checks matching the exact Python verifier (`Partition` size-4 witnesses, Binomial peak evaluation, and
identical-task `k = 2` bundling savings):

- **`NV1`** (`m = 3, k = 2`, `δ = 1/100`): adaptive cap `B_ad ≤ 75/74`, non-adaptive lower bound
  `B_na ≥ 150/101`, exact lower ratio `148/101 > 1.465`.
- **`NV2`** (`m = 3`, `(p, q) = (1/2, 1/4)`, `B = 12`): low-reliability reversal witnesses
  (`80/11 < 22/3` at `v = 4/3` and `696/85 < 42/5` at `v = 12/5`).
- **`NV3`** (`m = 4, k = 2`, `p = 1/2, q = 1/5`): exact rational PMF evaluations
  (`83/200, 47/100, 23/200` summing to `1`) and strict `TP_2` inequality (`91/4000 < 91/1000`).
- **`NV4`** (`m = 5, k = 2`): explicit non-prefix separation (`154/15 < 34/3`, gap `16/15`).
- **`NV5`** (`Partition`): YES `[1, 2, 3]` (`H = 3`, `τ = 144/71`) and NO `[2, 4, 8]`
  (`H = 7`, `τ = 784/391`), plus supplementary size-4 YES `[2, 3, 5, 6]` (`H = 8`, `τ = 1024/511`)
  and NO `[2, 2, 2, 4]` (`H = 5`, `τ = 400/199`).
-/

@[expose] public section

namespace AuditedMultitask

open Finset

/-! ### 1. NV1: Concrete `δ = 1/100` Adaptivity Gap (`m = 3, k = 2`) -/

/-- Exact rational ratio arithmetic for `NV1`: `(150/101) / (75/74) = 148/101 > 1.465`. -/
theorem nv1_adaptivity_gap_ratio :
    (150 / 101 : ℝ) / (75 / 74) = 148 / 101 ∧ (1465 / 1000 : ℝ) < 148 / 101 := by
  constructor <;> norm_num

/-- Concrete witness **`NonVacuitySpec (NV1)`** (`δ = 1/100`, `B_ad ≤ 75/74`, `B_na ≥ 150/101`). -/
theorem nv1_witness :
    ∃ I : MultitaskInstance 3, I.Valid ∧ IsAdaptGapInstance (1 / 100) I ∧
      (∃ T : AuditTree 3,
        T.Valid (uniformAuditFamily 3 2) ∧ T.BoundedPay (75 / 74) ∧ TreeImplementsFullEffort I T) ∧
      (∀ (B : ℝ) (C : NonAdaptiveContract 3),
        C.Valid (uniformAuditFamily 3 2) → C.BoundedBy (uniformAuditFamily 3 2) B →
        C.ImplementsFullEffort I → (150 / 101 : ℝ) ≤ B) :=
  nonVacuity_NV1

/-! ### 2. NV2: Concrete Low-Reliability Reversal (`(p, q) = (1/2, 1/4)`, `B = 12`) -/

/-- Exact rational strict-improvement checks for `NV2` against `k = 1` costs `22/3` and `42/5`. -/
theorem nv2_strict_beats :
    (80 / 11 : ℝ) < 22 / 3 ∧ (696 / 85 : ℝ) < 42 / 5 := by
  constructor <;> norm_num

/-- Concrete witness **`NonVacuitySpec (NV2)`** at `(p, q) = (1/2, 1/4)`, `B = 12`. -/
theorem nv2_witness :
    ∃ P : IdenticalParams, P.Valid ∧ IsLowRelParams P ∧
      (∃ C : NonAdaptiveContract 3,
        C.Valid Finset.univ ∧ C.BoundedBy Finset.univ 12 ∧
        C.ImplementsFullEffort (P.toMultitask 3) ∧
        totalNonAdaptCost (P.toMultitask 3) (fun _ => 4 / 3) C ≤ 80 / 11) ∧
      (∃ T : AuditTree 3,
        T.Valid Finset.univ ∧ T.BoundedPay 12 ∧ TreeImplementsFullEffort (P.toMultitask 3) T ∧
        totalTreeCost (P.toMultitask 3) (fun _ => 12 / 5) T ≤ 696 / 85) :=
  nonVacuity_NV2

/-! ### 3. NV3: Concrete Hypergeometric-Binomial PMF & Strict `TP_2` (`m = 4, k = 2`) -/

/-- Exact rational evaluations of `hyperBinomPMF 4 2 2 (1/2) (1/5)` at `s ∈ {0, 1, 2}`. -/
lemma hyperBinomPMF_4_2_2_vals :
    hyperBinomPMF 4 2 2 (1 / 2) (1 / 5) 0 = 83 / 200 ∧
    hyperBinomPMF 4 2 2 (1 / 2) (1 / 5) 1 = 47 / 100 ∧
    hyperBinomPMF 4 2 2 (1 / 2) (1 / 5) 2 = 23 / 200 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [hyperBinomPMF, binomConvPMF, binomPMF, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Nat.choose]

/-- Exact rational evaluations of `hyperBinomPMF 4 2 1 (1/2) (1/5)` at `s ∈ {0, 2}`. -/
lemma hyperBinomPMF_4_2_1_vals :
    hyperBinomPMF 4 2 1 (1 / 2) (1 / 5) 0 = 13 / 25 ∧
    hyperBinomPMF 4 2 1 (1 / 2) (1 / 5) 2 = 7 / 100 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [hyperBinomPMF, binomConvPMF, binomPMF, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Nat.choose]

/-- Exact rational evaluations of `hyperBinomPMF 4 2 3 (1/2) (1/5)` at `s ∈ {0, 2}`. -/
lemma hyperBinomPMF_4_2_3_vals :
    hyperBinomPMF 4 2 3 (1 / 2) (1 / 5) 0 = 13 / 40 ∧
    hyperBinomPMF 4 2 3 (1 / 2) (1 / 5) 2 = 7 / 40 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [hyperBinomPMF, binomConvPMF, binomPMF, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Nat.choose]

/-- Concrete witness **`NonVacuitySpec (NV3)`**: PMF normalization at `(4, 2, 2)` and strict `TP_2`
    minor `91/4000 < 91/1000` at `(l₁, l₂) = (1, 3)`, `(s₁, s₂) = (0, 2)`. -/
theorem nv3_witness :
    ∑ s ∈ Finset.range 3, hyperBinomPMF 4 2 2 (1 / 2) (1 / 5) s = 1 ∧
      hyperBinomPMF 4 2 1 (1 / 2) (1 / 5) 2 * hyperBinomPMF 4 2 3 (1 / 2) (1 / 5) 0 <
        hyperBinomPMF 4 2 1 (1 / 2) (1 / 5) 0 * hyperBinomPMF 4 2 3 (1 / 2) (1 / 5) 2 := by
  refine ⟨hyperBinomPMF_sum_one (by decide : 2 ≤ 4) (by decide : 2 ≤ 4) (1 / 2) (1 / 5), ?_⟩
  rcases hyperBinomPMF_4_2_1_vals with ⟨h10, h12⟩
  rcases hyperBinomPMF_4_2_3_vals with ⟨h30, h32⟩
  rw [h10, h12, h30, h32]
  norm_num

/-- Concrete check of the guarded second-difference identity `(3b-i)` at `(m, k, l, s) = (4, 2, 0, 2)`
    and `(p, q) = (1/2, 1/5)`: `Δ²_l F_2(0) = (2/12)(3/10)^2 · 1 = 3/200`. -/
theorem nv3_second_diff_concrete :
    hyperBinomTail 4 2 2 (1 / 2) (1 / 5) 2 - 2 * hyperBinomTail 4 2 1 (1 / 2) (1 / 5) 2 +
      hyperBinomTail 4 2 0 (1 / 2) (1 / 5) 2 = 3 / 200 := by
  have h := hyperBinomTail_second_diff (m := 4) (k := 2) (l := 0) (s := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 2) (1 / 5)
  rw [h]
  simp only [hyperBinomPMF, binomConvPMF, binomPMF, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

/-! ### 4. NV4: Concrete `m = 5, k = 2` Non-Prefix Strict Gap (`154/15 < 34/3`) -/

/-- Exact rational strict separation `34/3 - 154/15 = 16/15 > 0`. -/
theorem nv4_strict_gap_arith :
    (154 / 15 : ℝ) < 34 / 3 ∧ (34 / 3 : ℝ) - 154 / 15 = 16 / 15 := by
  constructor <;> norm_num

/-- Concrete witness **`NonVacuitySpec (NV4)`**: `m = 5, k = 2` non-prefix binding instance. -/
theorem nv4_witness :
    ∃ I : MultitaskInstance 5, I.Valid ∧ IsNonPrefixInstance I ∧
      (154 / 15 : ℝ) < 34 / 3 ∧
      (∀ T : AuditTree 5,
        T.Valid (uniformAuditFamily 5 2) → T.NonnegPay → TreeImplementsFullEffort I T →
        34 / 3 ≤ T.expectedPay I Finset.univ) := by
  rcases nonPrefix_witness_4a with ⟨⟨I, hIv, hInp⟩, hprop⟩
  rcases hprop I hIv hInp with ⟨_, _, hlb, _⟩
  exact ⟨I, hIv, hInp, by norm_num, hlb⟩

/-! ### 5. NV5: Concrete `Partition` YES/NO Witnesses (`[1, 2, 3]` / `[2, 4, 8]` & Size-4 Bonus) -/

/-- Canonical YES `Partition` input `[1, 2, 3]` with half-sum `H = 3`. -/
def partYes3 : Fin 3 → ℕ := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3

/-- Canonical NO `Partition` input `[2, 4, 8]` with odd half-sum `H = 7`. -/
def partNo3 : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 4 | _ => 8

lemma hasPartition_partYes3 : HasPartition partYes3 3 := by
  refine ⟨{(2 : Fin 3)}, ?_⟩
  simp [partYes3]

lemma not_hasPartition_partNo3 : ¬ HasPartition partNo3 7 := by
  rintro ⟨U, hU⟩
  have heven : 2 ∣ ∑ i ∈ U, partNo3 i := by
    refine Finset.dvd_sum fun i _ => ?_
    fin_cases i <;> decide
  rw [hU] at heven
  omega

/-- Concrete witness **`NonVacuitySpec (NV5)`**: YES `[1, 2, 3]` (`H = 3`, `τ = 144/71`) and
    NO `[2, 4, 8]` (`H = 7`, `τ = 784/391`). -/
theorem nv5_witness :
    let aYes : Fin 3 → ℕ := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3
    let aNo  : Fin 3 → ℕ := fun i => match i.val with | 0 => 2 | 1 => 4 | _ => 8
    HasPartition aYes 3 ∧
    (∃ I : MultitaskInstance 3, I.Valid ∧ IsPartitionInstance aYes 3 I ∧
      ∃ T : AuditTree 3,
        T.Valid (budgetAuditFamily aYes 3) ∧ T.NonnegPay ∧ TreeImplementsFullEffort I T ∧
        T.expectedPay I Finset.univ ≤ 144 / 71) ∧
    ¬ HasPartition aNo 7 ∧
    (∃ I : MultitaskInstance 3, I.Valid ∧ IsPartitionInstance aNo 7 I ∧
      ∀ T : AuditTree 3,
        T.Valid (budgetAuditFamily aNo 7) → T.NonnegPay → TreeImplementsFullEffort I T →
        (784 / 391 : ℝ) < T.expectedPay I Finset.univ) := by
  change HasPartition partYes3 3 ∧ _ ∧ ¬ HasPartition partNo3 7 ∧ _
  have hYesInst := partition_iff_minPay_4b partYes3 3 (by decide)
    (fun i => by fin_cases i <;> decide)
    (by simp [Fin.sum_univ_three, partYes3])
  have hNoInst := partition_iff_minPay_4b partNo3 7 (by decide)
    (fun i => by fin_cases i <;> decide)
    (by simp [Fin.sum_univ_three, partNo3])
  refine ⟨hasPartition_partYes3, ?_, not_hasPartition_partNo3, ?_⟩
  · rcases hYesInst with ⟨⟨I, hIv, hIp⟩, hiff⟩
    rcases (hiff I hIv hIp).mp hasPartition_partYes3 with ⟨T, hTv, hTnn, hTic, hTpay⟩
    refine ⟨I, hIv, hIp, T, hTv, hTnn, hTic, ?_⟩
    have hτ : (16 * (3 : ℝ) ^ 2) / (8 * (3 : ℝ) ^ 2 - 1) = 144 / 71 := by norm_num
    linarith
  · rcases hNoInst with ⟨⟨I, hIv, hIp⟩, hiff⟩
    refine ⟨I, hIv, hIp, fun T hTv hTnn hTic => lt_of_not_ge fun hle => ?_⟩
    have hτ : (16 * (7 : ℝ) ^ 2) / (8 * (7 : ℝ) ^ 2 - 1) = 784 / 391 := by norm_num
    have hpart : HasPartition partNo3 7 :=
      (hiff I hIv hIp).mpr ⟨T, hTv, hTnn, hTic, by linarith⟩
    exact not_hasPartition_partNo3 hpart

/-- Size-4 YES `Partition` input `[2, 3, 5, 6]` (`H = 8`, `τ = 1024/511`). -/
def partYes4 : Fin 4 → ℕ :=
  fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 5 | _ => 6

/-- Size-4 NO `Partition` input `[2, 2, 2, 4]` (`H = 5`, `τ = 400/199`). -/
def partNo4 : Fin 4 → ℕ :=
  fun i => match i.val with | 0 => 2 | 1 => 2 | 2 => 2 | _ => 4

/-- Supplementary size-4 `Partition` YES/NO witnesses (`[2, 3, 5, 6]` & `[2, 2, 2, 4]`). -/
theorem nv5_bonus_size4_witnesses :
    (HasPartition partYes4 8 ∧
      ∃ I : MultitaskInstance 4, I.Valid ∧ IsPartitionInstance partYes4 8 I ∧
        ∃ T : AuditTree 4,
          T.Valid (budgetAuditFamily partYes4 8) ∧ T.NonnegPay ∧ TreeImplementsFullEffort I T ∧
          T.expectedPay I Finset.univ ≤ 1024 / 511) ∧
    (¬ HasPartition partNo4 5 ∧
      ∃ I : MultitaskInstance 4, I.Valid ∧ IsPartitionInstance partNo4 5 I ∧
        ∀ T : AuditTree 4,
          T.Valid (budgetAuditFamily partNo4 5) → T.NonnegPay → TreeImplementsFullEffort I T →
          (400 / 199 : ℝ) < T.expectedPay I Finset.univ) := by
  have hHas4 : HasPartition partYes4 8 := by
    refine ⟨{(0 : Fin 4), (3 : Fin 4)}, ?_⟩
    simp [partYes4]
  have hNo4 : ¬ HasPartition partNo4 5 := by
    rintro ⟨U, hU⟩
    have heven : 2 ∣ ∑ i ∈ U, partNo4 i := by
      refine Finset.dvd_sum fun i _ => ?_
      fin_cases i <;> decide
    rw [hU] at heven
    omega
  have hYesInst := partition_iff_minPay_4b partYes4 8 (by decide)
    (fun i => by fin_cases i <;> decide)
    (by simp [Fin.sum_univ_four, partYes4])
  have hNoInst := partition_iff_minPay_4b partNo4 5 (by decide)
    (fun i => by fin_cases i <;> decide)
    (by simp [Fin.sum_univ_four, partNo4])
  refine ⟨⟨hHas4, ?_⟩, ⟨hNo4, ?_⟩⟩
  · rcases hYesInst with ⟨⟨I, hIv, hIp⟩, hiff⟩
    rcases (hiff I hIv hIp).mp hHas4 with ⟨T, hTv, hTnn, hTic, hTpay⟩
    have hτ : (16 * (8 : ℝ) ^ 2) / (8 * (8 : ℝ) ^ 2 - 1) = 1024 / 511 := by norm_num
    exact ⟨I, hIv, hIp, T, hTv, hTnn, hTic, by linarith⟩
  · rcases hNoInst with ⟨⟨I, hIv, hIp⟩, hiff⟩
    refine ⟨I, hIv, hIp, fun T hTv hTnn hTic => lt_of_not_ge fun hle => ?_⟩
    have hτ : (16 * (5 : ℝ) ^ 2) / (8 * (5 : ℝ) ^ 2 - 1) = 400 / 199 := by norm_num
    exact hNo4 ((hiff I hIv hIp).mpr ⟨T, hTv, hTnn, hTic, by linarith⟩)

/-! ### 6. Supplementary Concrete Checks (Russo Peak & Identical `k = 2` Bundling) -/

/-- Exact evaluation `binomPeak 3 (1/2) = 3/8` verifying the Stirling-free peak bound `(2b)`. -/
theorem nv_russo_peak_concrete :
    binomPeak 3 (1 / 2) = 3 / 8 ∧
      binomPeak 3 (1 / 2) ≤ 2 / Real.sqrt ((3 : ℝ) * (1 / 2) * (1 - 1 / 2) + 1) := by
  refine ⟨?_, binomPeak_le_two_div_sqrt 3 (by norm_num) (by norm_num)⟩
  simp only [binomPeak, maxOnRange, binomPMF]
  norm_num [Nat.choose]

/-- Concrete identical-task `m = 4, k = 2` bundling witness (`c = 1, p = 1/2, q = 1/4`, `ρ = 1/2`):
    separable optimum `8` vs. `k = 2` bundled AoN optimum `16/3` (exact ratio `3/2`). -/
theorem nv_posep_identical_concrete :
    let P : IdenticalParams := ⟨1, 1 / 2, 1 / 4⟩
    P.Valid ∧
    sepMinPayOpt (P.toMultitask 4) = 8 ∧
    (∃ C : NonAdaptiveContract 4,
      C.Valid (uniformAuditFamily 4 2) ∧ C.IsAoN (uniformAuditFamily 4 2) ∧
      C.ImplementsFullEffort (P.toMultitask 4) ∧
      C.expectedPay (P.toMultitask 4) Finset.univ = 16 / 3) := by
  intro P
  have hP : P.Valid := by
    refine ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P]⟩
  have hsep : sepMinPayOpt (P.toMultitask 4) = 8 := by
    simp only [sepMinPayOpt, IdenticalParams.toMultitask, MultitaskInstance.rho, P,
      Fin.sum_univ_four]
    norm_num
  rcases identical_minPay_attain (m := 4) (k := 2) hP (by decide) (by decide) with
    ⟨C, hCv, hCaon, hCic, hCpay⟩
  have hval : ((4 : ℕ) : ℝ) * P.c / (1 - P.rho ^ 2) = 16 / 3 := by
    simp only [IdenticalParams.rho, P]
    norm_num
  exact ⟨hP, hsep, C, hCv, hCaon, hCic, hCpay.trans hval⟩

/-! ### 7. Combined `NonVacuitySpec` Assembly -/

/-- Complete verification of `NonVacuitySpec` (`NV1`–`NV5`). -/
theorem nonVacuitySpec_proved : NonVacuitySpec :=
  ⟨nv1_witness, nv2_witness, nv3_witness, nv4_witness, nv5_witness⟩

end AuditedMultitask

end
