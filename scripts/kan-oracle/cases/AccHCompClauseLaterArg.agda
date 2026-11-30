{-# OPTIONS --cubical #-}
module AccHCompClauseLaterArg where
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
-- a later argument is transported along the hfill (trFillTel)
app : ∀ {n} → Vec A n → Nat → Nat
app [] k = k
app (x ∷ xs) k = suc (app xs k)
t : (ψ : I) (v : Vec A m) (k : Nat) →
    app (hcomp {φ = ψ} (λ _ _ → v) v) k
      ≡ comp (λ _ → Nat) {ψ} (λ i o → app v (transp (λ _ → Nat) (~ i) k)) (app v (transp (λ _ → Nat) i1 k))
t ψ v k = λ _ → app (hcomp {φ = ψ} (λ _ _ → v) v) k
