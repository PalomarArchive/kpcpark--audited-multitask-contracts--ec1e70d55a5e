import AuditedMultitask.Statement
import AuditedMultitask.Core
import AuditedMultitask.PoSep
import AuditedMultitask.AdaptGap
import AuditedMultitask.Russo
import AuditedMultitask.PhaseBase
import AuditedMultitask.PhaseMain
import AuditedMultitask.TP2
import AuditedMultitask.TwoConstraint
import AuditedMultitask.Complexity
import AuditedMultitask.NonVacuity
import AuditedMultitask.Master

/-!
# AuditedMultitask

Thin zero-declaration root barrel importing all 12 acyclic Lean 4.36.0 modules for
*Audited Multitask Contracts under Verification Bottlenecks* (AMC-VB).
All proof-free definitions and top-level `: Prop` specifications live in
`AuditedMultitask/Statement.lean`, and all top-level proofs are assembled in
`AuditedMultitask/Master.lean` (`auditedMultitaskMasterSpec`).
-/
