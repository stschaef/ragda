module AccBig where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

t : primShowInteger (negsuc 123456789012345678901234567890) ≡ "-123456789012345678901234567891"
t = refl
