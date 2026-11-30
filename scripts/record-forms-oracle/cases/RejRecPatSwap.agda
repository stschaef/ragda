-- The record pattern binds the fields by NAME, not by position: swapping
-- the written order must not swap the values.
module RejRecPatSwap where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

swap : {A B : Set} → A × B → B × A
swap record { snd = b ; fst = a } = record { fst = b ; snd = a }

t1 : swap (1 , 2) ≡ (1 , 2)
t1 = refl
