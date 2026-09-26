module AccNegSucZero where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

t : primShowInteger (negsuc 0) ≡ "-1"
t = refl
