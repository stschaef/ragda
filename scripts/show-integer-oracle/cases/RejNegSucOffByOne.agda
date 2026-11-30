module RejNegSucOffByOne where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

t : primShowInteger (negsuc 4) ≡ "-4"
t = refl
