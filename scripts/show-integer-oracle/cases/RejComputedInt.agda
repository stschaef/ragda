module RejComputedInt where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

f : Nat → Int
f n = negsuc n

t : primShowInteger (f 2) ≡ "-2"
t = refl
