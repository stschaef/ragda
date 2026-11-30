-- An omitted field is a wildcard; the named one is still the one bound.
module RejRecPatOmitted where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

second : {A : Set} {B : A → Set} (p : Σ A B) → B (Σ.fst p)
second record { snd = b } = b

t3 : second {B = λ _ → Nat} (3 , 4) ≡ 3
t3 = refl
