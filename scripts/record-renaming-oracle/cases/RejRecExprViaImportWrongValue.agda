module RejRecExprViaImportWrongValue where

open import Agda.Builtin.Equality
open import Setoid
open import Mid

postulate
  A   : Set
  R Q : A → A → Set

s : S
s = record { Carrier = A ; _≈_ = R }

_ : rel s ≡ Q
_ = refl
