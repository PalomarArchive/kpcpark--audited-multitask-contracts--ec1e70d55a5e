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
public import AuditedMultitask.Master

/-!
# AuditedMultitask

Thin zero-declaration root barrel importing all 12 acyclic Lean 4.36.0 modules for
*Audited Multitask Contracts under Verification Bottlenecks* (AMC-VB).
All proof-free definitions and top-level `: Prop` specifications live in
`AuditedMultitask/Statement.lean`, and all top-level proofs are assembled in
`AuditedMultitask/Master.lean` (`auditedMultitaskMasterSpec`).
-/
