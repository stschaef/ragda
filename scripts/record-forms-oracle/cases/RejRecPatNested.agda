-- Nested record patterns: thd picks the third component.
module RejRecPatNested where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

thd : Nat × (Nat × Nat) → Nat
thd record { snd = record { snd = c } } = c

t4 : thd (1 , (2 , 3)) ≡ 2
t4 = refl
