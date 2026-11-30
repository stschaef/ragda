{-# OPTIONS --inversion-max-depth=1 #-}
module AccInversionInWhereDepth1 where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

F : Nat → Set
F zero    = Nat
F (suc n) = Nat × F n

r : Nat → Nat
r x = x
  where
  p : F _ ≡ Nat
  p = refl
