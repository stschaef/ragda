-- Even in an irrelevant position, an irrelevant projection needs
-- --irrelevant-projections (ProjectionIsIrrelevant, issue #2170).
module RejProjInIrrelevantPosition where

record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A

resquash : {A : Set} → Squash A → Squash A
resquash s = squash (Squash.unsquash s)
