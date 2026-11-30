{-# OPTIONS --cubical #-}
module AccHCompClauseVec where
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
-- a function on an indexed family computes on hcomp by its generated clause
-- (createMissingHCompClause): comp over the target of the calls on the sides
t : (ψ : I) (v : Vec A m) →
    map g (hcomp {φ = ψ} (λ _ _ → v) v) ≡ comp (λ _ → Vec B m) {ψ} (λ i o → map g v) (map g v)
t ψ v = λ _ → map g (hcomp {φ = ψ} (λ _ _ → v) v)
