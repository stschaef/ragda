-- An overloaded projection with no visible argument and an expected type
-- that is only a meta (`g` has no signature): the first case of
-- `inferOrCheckProjApp` postpones on the meta, nothing ever solves it, and
-- `agda` 2.9.0 reports unsolved constraints.  A port that picked the first
-- candidate would accept `g = f` with `g : R → Bool`.
module RejProjNotApplied where

data Bool : Set where
  true false : Bool

record R : Set where
  field f : Bool
open R

record S : Set where
  field f : Bool
open S

g = f
