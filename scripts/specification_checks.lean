module

public import AuditedMultitask

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying:
1. Negative traps for `MultitaskInstance.Valid`, `IsDownwardClosed`, `AuditTree.Valid`,
   `AuditTree.NonnegPay`, and `AuditTree.BoundedPay` (zero effort cost, `q ≥ p`, empty family,
   missing `∅`, repeated task query along a path, capacity violation, negative transfer, and
   cap violation are all rejected).
2. Positive examples, exact `A3` (`k = m`) recovery, `uniformAuditFamily 3 2` cardinality `7`,
   and `budgetAuditFamily` membership checks.
3. Exact worked-example regime thresholds and costs (`m = 2, c = 1, p = 3/4, q = 1/2, B = 8`)
   plus concrete witnesses from `NonVacuitySpec` (`NV1`–`NV5`).
4. Canonical-anchor baseline reproductions (`FoundationSpec` `F1`–`F5`).
-/

public section

namespace AuditedMultitask.SpecChecks

open Finset

/-! ### 1. Negative Trap Counterexamples -/

theorem invalid_zero_effort_cost :
    let I : MultitaskInstance 1 := { c := fun _ => 0, p := fun _ => 1 / 2, q := fun _ => 1 / 4 }
    ¬ I.Valid := by
  intro I h
  have h0 := h.1 ⟨0, by decide⟩
  simp [I] at h0

theorem invalid_q_eq_p :
    let I : MultitaskInstance 1 := { c := fun _ => 1, p := fun _ => 1 / 2, q := fun _ => 1 / 2 }
    ¬ I.Valid := by
  intro I h
  have h0 := h.2.2.1 ⟨0, by decide⟩
  simp [I] at h0

theorem invalid_empty_audit_family :
    ¬ IsDownwardClosed (∅ : Finset (Finset (Fin 2))) := by
  intro h
  exact Finset.not_nonempty_empty h.1

theorem invalid_non_downward_closed :
    ¬ IsDownwardClosed ({({(0 : Fin 2)} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
  intro h
  have hmem : (∅ : Finset (Fin 2)) ∈ ({({(0 : Fin 2)} : Finset (Fin 2))} : Finset (Finset (Fin 2))) :=
    h.2 {0} (by simp) ∅ (Finset.empty_subset _)
  simp at hmem

theorem invalid_repeated_task_query :
    let T : AuditTree 2 :=
      AuditTree.query 0
        (AuditTree.query 0 (AuditTree.leaf 1) (AuditTree.leaf 0))
        (AuditTree.leaf 0)
    ¬ T.Valid (uniformAuditFamily 2 2) := by
  intro T h
  simp [T, AuditTree.Valid, AuditTree.ValidAt, AuditTree.query, AuditTree.leaf] at h

theorem invalid_exceeds_capacity_k1 :
    let T : AuditTree 2 :=
      AuditTree.query 0
        (AuditTree.query 1 (AuditTree.leaf 1) (AuditTree.leaf 0))
        (AuditTree.leaf 0)
    ¬ T.Valid (uniformAuditFamily 2 1) := by
  intro T h
  simp only [T, AuditTree.Valid, AuditTree.ValidAt, AuditTree.query, AuditTree.leaf,
    Bool.cond_true, Bool.cond_false] at h
  have hcard : ({(1 : Fin 2), (0 : Fin 2)} : Finset (Fin 2)).card ≤ 1 :=
    (Finset.mem_filter.mp h.2.2.1.2.1).2
  have hc2 : ({(1 : Fin 2), (0 : Fin 2)} : Finset (Fin 2)).card = 2 := by decide
  omega

theorem invalid_negative_transfer :
    ¬ (AuditTree.leaf (-1 : ℝ) : AuditTree 1).NonnegPay := by
  simp [AuditTree.leaf, AuditTree.NonnegPay]

theorem invalid_cap_exceeded :
    ¬ (AuditTree.leaf (5 : ℝ) : AuditTree 1).BoundedPay 4 := by
  simp [AuditTree.leaf, AuditTree.BoundedPay]
  norm_num

/-! ### 2. Positive Family & Dual-Definition Checks -/

theorem uniformAuditFamily_3_2_card :
    (uniformAuditFamily 3 2).card = 7 := by
  decide

theorem uniformAuditFamily_3_3_eq_univ :
    uniformAuditFamily 3 3 = Finset.univ :=
  uniformAuditFamily_self 3

theorem budgetAuditFamily_partYes3_checks :
    ({0, 1} : Finset (Fin 3)) ∈ budgetAuditFamily partYes3 3 ∧
    ({2} : Finset (Fin 3)) ∈ budgetAuditFamily partYes3 3 ∧
    (Finset.univ : Finset (Fin 3)) ∉ budgetAuditFamily partYes3 3 := by
  decide

/-! ### 3. Worked Example (`m = 2, c = 1, p = 3/4, q = 1/2, B = 8`) & Non-Vacuity Anchors -/

theorem worked_example_phase_thresholds :
    let p : ℝ := 3 / 4
    let q : ℝ := 1 / 2
    let m : ℝ := 2
    let c : ℝ := 1
    let B : ℝ := 8
    1 ≤ p + q ∧
    m * c / (p - q) = B ∧
    p * q / (2 - p - q) = 1 / 2 ∧
    p * q / (1 - q) = 3 / 4 ∧
    m * c / (p ^ 2 - q ^ 2) = 32 / 5 ∧
    -- Regime II at λ = 5/8 (v = 5): ff2 = 53/5 < k1 = 11 < aon2 = 58/5
    (32 / 5 : ℝ) * (p ^ 2 + (5 / 8) * (1 + p)) = 53 / 5 ∧
    m * c * (p + 5 / 8) / (p - q) = 11 ∧
    (32 / 5 : ℝ) * (p ^ 2 + 2 * (5 / 8)) = 58 / 5 ∧
    -- Regime III at λ = 1/4 (v = 2): aon2 = 34/5 < k1 = 8
    (32 / 5 : ℝ) * (p ^ 2 + 2 * (1 / 4)) = 34 / 5 ∧
    m * c * (p + 1 / 4) / (p - q) = 8 := by
  norm_num

/-! ### 4. Direct Spec Lock Reproductions -/

example : FoundationSpec := foundationSpec
example : MainTheorem1Spec := mainTheorem1Spec
example : MainTheorem2Spec := mainTheorem2Spec
example : MainTheorem3Spec := mainTheorem3Spec
example : MainTheorem4Spec := mainTheorem4Spec
example : NonVacuitySpec := nonVacuitySpec

end AuditedMultitask.SpecChecks

#eval IO.println "SPECIFICATION_CHECKS_PASS"

end
