{-# OPTIONS --cubical #-}
module AccHCompClauseSusp where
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
-- the same at a HIT
swap : ∀ {X} → Susp X → Susp X
swap north = south
swap south = north
swap (merid x i) = merid x (~ i)
t : (ψ : I) (v : Susp A) →
    swap (hcomp {φ = ψ} (λ _ _ → v) v) ≡ comp (λ _ → Susp A) {ψ} (λ i o → swap v) (swap v)
t ψ v = λ _ → swap (hcomp {φ = ψ} (λ _ _ → v) v)
