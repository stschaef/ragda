-- Using the irrelevant projection relevantly: a proof of A from Squash A.
module RejProjPrefix where

record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A

bad : {A : Set} → Squash A → A
bad s = Squash.unsquash s
