{-# OPTIONS --cubical #-}
module AccHCompCatchallOnly where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primComp to comp; primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
data Vec (X : Set) : Nat → Set where
  [] : Vec X zero
  _∷_ : ∀ {n} → X → Vec X n → Vec X (suc n)
data Susp (X : Set) : Set where
  north south : Susp X
  merid : X → north ≡ south
map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
postulate
  A B : Set
  g : A → B
  m : Nat
-- no split, so no hcomp clause: the catch-all is taken
k : ∀ {n} → Vec A n → Bool
k _ = true
t : (ψ : I) (v : Vec A m) → k (hcomp {φ = ψ} (λ _ _ → v) v) ≡ true
t ψ v = λ _ → true
