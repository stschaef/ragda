{-# OPTIONS --cubical #-}
module RejCovIxCubicalMissing where
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f (x ∷ xs) = f x ∷ map f xs
