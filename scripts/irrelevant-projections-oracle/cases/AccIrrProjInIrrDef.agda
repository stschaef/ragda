{-# OPTIONS --irrelevant-projections #-}
-- An irrelevant projection used in an irrelevant definition.
module AccIrrProjInIrrDef where
record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A
open Squash
.out : {A : Set} → Squash A → A
out s = unsquash s
