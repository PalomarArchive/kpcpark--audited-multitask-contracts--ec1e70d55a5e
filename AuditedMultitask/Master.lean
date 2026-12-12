module

public import AuditedMultitask.Statement
public import AuditedMultitask.Core
public import AuditedMultitask.PoSep
public import AuditedMultitask.AdaptGap
public import AuditedMultitask.Russo
public import AuditedMultitask.PhaseBase
public import AuditedMultitask.PhaseMain
public import AuditedMultitask.TP2
public import AuditedMultitask.TwoConstraint
public import AuditedMultitask.Complexity
public import AuditedMultitask.NonVacuity

/-!
# Master Barrel — Audited Multitask Contracts under Verification Bottlenecks (AMC-VB)
## `AuditedMultitask/Master.lean`

Thin master assembly discharging every top-level `: Prop` specification exported by
`AuditedMultitask/Statement.lean` verbatim from the 10 proof modules with zero `sorry`,
zero custom `axiom`, and zero `native_decide`:

1. `foundationSpec : FoundationSpec` — Observation probability normalization, non-adaptive-to-tree
   embedding, exact `k = m` recovery of `A3` / Laux (2001), general separable audit optima, and
   Mitten (1960) / Simon–Kadane (1975) fail-fast adjacent-swap rule.
2. `mainTheorem1Spec : MainTheorem1Spec` — Universal adaptive-to-non-adaptive `Min-Pay` collapse
   (`B = ∞`), identical closed form `mc / (1 - ρ^k)`, exact `PoSep_MinPay(m, k) = PoSep_MinBudget(m, k) = k`,
   strict finite-`B` adaptivity separation (`m = 3, k = 2`, ratio `→ 3/2`, universal `≤ k`),
   and division-free fail-fast sequential AoN verification savings.
3. `mainTheorem2Spec : MainTheorem2Spec` — Universal Budget–Verification Uncertainty Principle,
   spot-audit tightness, finite-`B` Stackelberg equilibrium attainment, Stirling-free binomial
   peak bound `b*(n, p) ≤ 2 / √(n p (1-p) + 1)`, exact Russo–Abel & TV `Min-Budget` barrier,
   exact-`k` AoN separation, exact 3-regime anti-bundling phase diagram (`p + q ≥ 1`),
   unconditional adaptive threshold, bounded AoN batch size, and low-reliability reversal.
4. `mainTheorem3Spec : MainTheorem3Spec` — Division-free Hypergeometric-Binomial `TP_2` (MLRP),
   randomized `k`-audit threshold optimality (`Min-Budget` & `Budgeted Min-Pay`), guarded exact
   second-difference identity, and self-contained 2-constraint IC reduction for all `1 ≤ k ≤ m`.
5. `mainTheorem4Spec : MainTheorem4Spec` — IC-slack submodularity, exact `k = 2` `s`-`t` Min-Cut
   identity, `k = 1` closed form, explicit `m = 5, k = 2` non-prefix binding witness
   (`154/15 < 34/3`), and exact `HasPartition ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)` NP-hardness equivalence.
6. `nonVacuitySpec : NonVacuitySpec` — Concrete rational/integer witnesses (`NV1`–`NV5`) across
   all four headline theorems.
7. `auditedMultitaskMasterSpec : AuditedMultitaskMasterSpec` — Master conjunction of all six specifications.
-/

@[expose] public section

namespace AuditedMultitask

/-- Foundational & classical-anchor recovery specification (`F1`–`F5`). -/
theorem foundationSpec : FoundationSpec :=
  ⟨fun _ I S A hI => ⟨fun Y _ => obsProb_nonneg hI S A Y, obsProb_sum_one I S A⟩,
   fun _ I F v C hI hF hC => nonAdaptive_to_auditTree I F v C hI hF hC,
   fun _ P hP hm => foundation_F3_recovery P hP hm,
   fun _ _ _ hI hk1 hkm =>
     ⟨fun _ hC hCic => separable_minPay_lower hI hC hCic,
      separable_minPay_attain hI hk1 hkm,
      fun B _ hC hCb hCic => separable_minBudget_lower hI B hC hCb hCic,
      separable_minBudget_attain hI hk1 hkm⟩,
   fun _ I v i j pre suf hI hswap => mitten_adjacent_swap I v i j pre suf hI hswap⟩

/-- **Main Theorem 1**: Adaptive-to-non-adaptive `Min-Pay` collapse, exact `PoSep(m, k) = k`,
    strict finite-`B` adaptivity separation (`m = 3, k = 2`, `→ 3/2`), universal `≤ k`, and
    fail-fast sequential AoN verification savings. -/
theorem mainTheorem1Spec : MainTheorem1Spec := by
  have h1a : ∀ (m : ℕ) (I : MultitaskInstance m) (F : Finset (Finset (Fin m))),
      I.Valid → IsDownwardClosed F →
      (∀ T : AuditTree m, T.Valid F → T.NonnegPay → TreeImplementsFullEffort I T →
        ∃ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w ∧
          ∑ A ∈ F, w A = T.expectedPay I Finset.univ) ∧
      (∀ w : Finset (Fin m) → ℝ, MinPayLPFeasible I F w →
        ∃ C : NonAdaptiveContract m, C.Valid F ∧ C.IsAoN F ∧ C.ImplementsFullEffort I ∧
          C.expectedPay I Finset.univ = ∑ A ∈ F, w A) :=
    fun _ I F hI hF => mainTheorem1a I F hI hF
  exact ⟨h1a,
   fun _ _ _ hP hk1 hkm =>
     ⟨fun T hTv hTnn hTic => identical_minPay_lower hP hk1 hkm T hTv hTnn hTic,
      identical_minPay_attain hP hk1 hkm⟩,
   fun _ _ _ hI hk1 hkm =>
     ⟨fun T hTv hTnn hTic => posep_minPay_upper hI hk1 hkm T hTv hTnn hTic,
      fun B T hTv hTb hTic => posep_minBudget_upper hI hk1 hkm B T hTv hTb hTic⟩,
   fun _ _ _ hk1 hkm hε =>
     ⟨posep_minPay_tight hk1 hkm hε, posep_minBudget_tight hk1 hkm hε⟩,
   mainTheorem1c_adaptivity_gap,
   fun _ _ _ _ hI hk1 hkm hB had => adaptivity_gap_universal_upper hI hk1 hkm hB had,
   fun _ _ _ _ hP hk1 hkm hv => failFast_aon_savings hP hk1 hkm hv⟩

/-- **Main Theorem 2**: Budget–Verification Uncertainty Principle, equilibrium attainment,
    Stirling-free binomial peak & Russo–Abel/TV barriers, exact 3-regime anti-bundling
    phase diagram, unconditional adaptive threshold, bounded AoN batch size, and reversal. -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  ⟨fun _ I F v B T hI hv hB hTv hTb hTic =>
     uncertainty_principle I F v B T hI hv hB hTv hTb hTic,
   fun _ I F v B hI hm hF hsing hv hB =>
     spotAudit_tightness I F v B hI hm hF hsing hv hB,
   fun _ I F v B hI hF hB hv hfeas =>
     finite_budget_equilibrium_attainment I F v B hI hF hB hv hfeas,
   fun n _ hp0 hp1 => binomPeak_le_two_div_sqrt n hp0 hp1,
   fun _ _ _ _ _ hP hk1 hkm hp1 hCv hCb hCic =>
     russo_abel_minBudget_barrier hP hk1 hkm hp1 hCv hCb hCic,
   fun _ _ _ _ _ hP hk1 hkm hCv hCaon hcard hCb hCic =>
     exactK_aon_minBudget_barrier hP hk1 hkm hCv hCaon hcard hCb hCic,
   mainTheorem2c⟩

/-- **Main Theorem 3**: Division-free Hypergeometric-Binomial `TP_2` (MLRP), randomized
    `k`-audit threshold optimality, guarded second-difference identity, and exact
    2-constraint IC reduction for all `1 ≤ k ≤ m`. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  ⟨fun _ _ _ _ _ _ _ _ _ hkm hq0 hqp hp1 hl hl₂ hs _ =>
     hyperBinomPMF_tp2 hkm hq0 hqp hp1 (le_of_lt hl) hl₂ (le_of_lt hs),
   fun _ _ _ _ _ hP hk1 hkm hB0 hCv hCb hCic =>
     threshold_optimality_3a hP hk1 hkm hB0 hCv hCb hCic,
   fun _ _ p q hm hl _ _ _ => hyperBinomTail_second_diff_k1 hm hl p q,
   fun _ _ _ _ p q hk2 hkm hl hs1 hsk _ _ _ =>
     hyperBinomTail_second_diff hk2 hkm hl hs1 hsk p q,
   fun _ _ _ _ _ _ _ hP hk1 hkm hB0 hCv hT =>
     two_constraint_reduction_3b hP hk1 hkm hB0 hCv hT⟩

/-- **Main Theorem 4**: IC-slack submodularity, exact `k = 2` `s`-`t` Min-Cut identity,
    `k = 1` closed form, explicit `m = 5, k = 2` non-prefix failure (`154/15 < 34/3`),
    and exact `HasPartition ↔ Min-Pay ≤ 16 H^2 / (8 H^2 - 1)` NP-hardness equivalence. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  ⟨fun _ I F w hI hw T₁ T₂ => icSlack_submodular I F w hI hw T₁ T₂,
   fun _ I w hI hw =>
     ⟨fun i j => minCutEdgeWeight_nonneg I w hI hw i j, fun T => stCutCap_eq_icSlack I w T⟩,
   fun _ I hI _ => minPayLP_k1_closed_form I hI,
   nonPrefix_witness_4a,
   fun _ a H hH ha hsum => partition_iff_minPay_4b a H hH ha hsum⟩

/-- Concrete rational/integer non-vacuity witnesses (`NV1`–`NV5`) across all four main theorems. -/
theorem nonVacuitySpec : NonVacuitySpec :=
  nonVacuitySpec_proved

/-- **Master Specification**: conjunction of all six verified AMC-VB specifications. -/
theorem auditedMultitaskMasterSpec : AuditedMultitaskMasterSpec :=
  ⟨foundationSpec, mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec,
   mainTheorem4Spec, nonVacuitySpec⟩

end AuditedMultitask

end
