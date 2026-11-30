-- Second twin of AccProjPatOpenSelfCopy: the type of `.el` is the `ob` of
-- the record being defined (`Bool`), not the opened copy's `ob C`.
module RejProjPatOpenSelfCopyType where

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
  D .el = el C
  D .nx = 0
