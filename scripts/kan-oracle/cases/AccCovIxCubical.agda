{-# OPTIONS --cubical #-}
module AccCovIxCubical where
open import Agda.Primitive.Cubical renaming (primTransp to transp; primHComp to hcomp; primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
-- the same under --cubical, with the function used at a constructor
map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
postulate
  A : Set
  a : A
t : map (λ x → x) (a ∷ []) ≡ (a ∷ [])
t = λ _ → a ∷ []
