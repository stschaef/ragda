-- The let before a field is a *value* in the field's type: m is suc n, so
-- refl cannot inhabit m ≡ n.  A let bound to an opaque meta would be solved
-- by the refl and accept this.
module RejInterleaveFieldType where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field n : Nat
  m = suc n
  field p : m ≡ n

r : R
r = record { n = 2 ; p = refl }
