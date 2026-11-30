{-# OPTIONS --inversion-max-depth=3 #-}
module RejInversionDepth3 where
-- tag: UnsolvedConstraints

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

F : Nat → Set
F zero    = Nat
F (suc n) = Nat × F n

p : F _ ≡ (Nat × (Nat × (Nat × Nat)))
p = refl
