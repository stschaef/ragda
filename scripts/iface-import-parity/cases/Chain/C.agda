module C where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A
infixr 5 _∷_

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)
