-- A field defined in terms of another: fst = snd + 3 is 10, not 7.
module RejRecWhereValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P : Set where
  constructor _,_
  field
    fst : Nat
    snd : Nat

p₁ : P
p₁ = record where
  snd = 7
  fst = snd + 3

t₁ : p₁ ≡ (7 , 7)
t₁ = refl
