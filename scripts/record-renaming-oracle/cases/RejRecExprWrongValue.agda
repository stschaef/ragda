module RejRecExprWrongValue where

open import Agda.Builtin.Equality
open import Setoid renaming (_≈_ to _~_)

postulate
  A   : Set
  R Q : A → A → Set

rel : (s : S) → Carrier s → Carrier s → Set
rel s = _~_ s

s : S
s = record { Carrier = A ; _≈_ = R }

_ : rel s ≡ Q
_ = refl
