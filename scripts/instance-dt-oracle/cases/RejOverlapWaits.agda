module RejOverlapWaits where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record C (A : Set) : Set where
  field val : Nat
open C
record Wrap (f : Nat → Set) : Set where
  constructor w
instance
  cdef : {A : Set} → C A
  cdef = record { val = 0 }
  {-# OVERLAPPABLE cdef #-}
  cnat : C Nat
  cnat = record { val = 1 }
g : {f : Nat → Set} {{c : C (f 0)}} → Wrap f → Nat
g {{c}} _ = val c
test : g (w {λ _ → Bool}) ≡ 1
test = refl
