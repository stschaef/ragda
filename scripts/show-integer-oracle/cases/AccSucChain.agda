module AccSucChain where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

t : primShowInteger (pos (suc (suc zero))) ≡ "2"
t = refl
