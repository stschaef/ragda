{-# OPTIONS --cubical-compatible #-}
module AccCovIxHead where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
-- splitting an indexed family under --cubical-compatible (computeHCompSplit's
-- hcomp branch is generated upstream, not written by the user)
head : ∀ {A n} → Vec A (suc n) → A
head (x ∷ _) = x
map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
