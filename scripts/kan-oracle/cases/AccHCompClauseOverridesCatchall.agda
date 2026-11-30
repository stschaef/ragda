{-# OPTIONS --cubical #-}
module AccHCompClauseOverridesCatchall where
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
h : ∀ {n} → Vec A n → Bool
h [] = true
h _ = false
t : (ψ : I) (v : Vec A m) →
    h (hcomp {φ = ψ} (λ _ _ → v) v) ≡ comp (λ _ → Bool) {ψ} (λ i o → h v) (h v)
t ψ v = λ _ → h (hcomp {φ = ψ} (λ _ _ → v) v)
