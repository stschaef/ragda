module AccComputedSub where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

t : primShowInteger (pos (3 + 4)) ≡ "7"
t = refl
