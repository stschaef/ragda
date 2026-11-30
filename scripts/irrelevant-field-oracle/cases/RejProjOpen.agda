-- Through a record module application: `open Squash s` makes `unsquash`
-- the projection applied to s.
module RejProjOpen where

record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A

bad : {A : Set} → Squash A → A
bad s = unsquash
  where open Squash s
