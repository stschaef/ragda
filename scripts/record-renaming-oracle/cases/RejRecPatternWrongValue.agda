module RejRecPatternWrongValue where

open import Agda.Builtin.Equality
open import Setoid renaming (_≈_ to _~_)

postulate
  A   : Set
  R Q : A → A → Set

rel : (s : S) → Carrier s → Carrier s → Set
rel s = _~_ s

get : (s : S) → Carrier s → Carrier s → Set
get record { Carrier = C ; _≈_ = r } = r

s : S
s = record { Carrier = A ; _≈_ = R }

_ : get s ≡ Q
_ = refl
