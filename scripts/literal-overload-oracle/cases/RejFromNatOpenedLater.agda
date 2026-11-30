-- The twin of AccFromNatNotInScope: once M is opened, fromNat is in scope
-- unqualified and `3 : Nat` is `fromNat 3`, which has no Nat instance.
module RejFromNatOpenedLater where
open import Agda.Builtin.Nat

module M where
  record IsNumber (A : Set) : Set where
    field fromNat : Nat → A
  open IsNumber {{...}} public

{-# BUILTIN FROMNAT M.fromNat #-}

ok : Nat
ok = 3

open M

n : Nat
n = 3
