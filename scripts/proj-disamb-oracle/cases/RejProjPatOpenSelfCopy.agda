-- The twin of AccProjPatOpenSelfCopy: the clauses define the fields they
-- name, so `D .el` is `true`, not `false` (a pick of the wrong field, or of
-- the copy's own value `el C`, would not be caught by typing alone).
module RejProjPatOpenSelfCopy where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set₁ where
  field
    ob : Set
    el : ob
    nx : Nat

module _ (C : R) where
  open R C

  open R
  D : R
  D .ob = Bool
  D .el = true
  D .nx = suc (nx C)

  t1 : R.el D ≡ false
  t1 = refl
