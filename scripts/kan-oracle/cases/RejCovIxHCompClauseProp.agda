{-# OPTIONS --cubical --prop #-}
module RejCovIxHCompClauseProp where
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
-- the hcomp clause upstream must build composes the target; a Prop target
-- cannot be composed (createMissingHCompClause's CannotCreateMissingClause)
data ⊤ : Agda.Primitive.Prop where
  tt : ⊤
f : ∀ {A n} → Vec A n → ⊤
f [] = tt
f (x ∷ xs) = tt
