-- Issue #4925: overloading applies only when the FROMNAT function is in
-- scope *unqualified*.  Here it is bound but only reachable as M.fromNat, so
-- `3 : Nat` stays a raw literal even though there is no Nat instance.
module AccFromNatNotInScope where
open import Agda.Builtin.Nat

module M where
  record IsNumber (A : Set) : Set where
    field fromNat : Nat → A
  open IsNumber {{...}} public

{-# BUILTIN FROMNAT M.fromNat #-}

n : Nat
n = 3
