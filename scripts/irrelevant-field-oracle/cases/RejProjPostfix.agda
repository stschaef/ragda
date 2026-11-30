-- The postfix form of RejProjPrefix.
module RejProjPostfix where

record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A
open Squash

bad : {A : Set} → Squash A → A
bad s = s .unsquash
