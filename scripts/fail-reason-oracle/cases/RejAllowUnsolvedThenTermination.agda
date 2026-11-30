{-# OPTIONS --cubical-compatible --allow-unsolved-metas #-}
-- Fail/Issue921's shape.  `Ctx`'s constructor type is blocked on the hole,
-- so its UsableAtModality check stays a constraint.  Under
-- --allow-unsolved-metas that is no error, the batch run carries it on
-- (upstream's checkDecl), and the later termination failure is the verdict.
-- tag: TerminationIssue
module RejAllowUnsolvedThenTermination where

data Ctx : Set

postulate
  Ty : Ctx → Set

data Ctx where
  _·_ : (Γ : Ctx) → Ty {!!} → Ctx

loop : Ctx → Ctx
loop Γ = loop Γ
