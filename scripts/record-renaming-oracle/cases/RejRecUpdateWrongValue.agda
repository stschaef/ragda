module RejRecUpdateWrongValue where

open import Agda.Builtin.Equality
open import Setoid renaming (_≈_ to _~_)

postulate
  A   : Set
  R Q : A → A → Set

rel : (s : S) → Carrier s → Carrier s → Set
rel s = _~_ s

s t : S
s = record { Carrier = A ; _≈_ = R }
t = record s { _≈_ = Q }

_ : rel t ≡ R
_ = refl
