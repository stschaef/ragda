module AccNeutralStuck where

open import Agda.Builtin.Nat
open import Agda.Builtin.Int
open import Agda.Builtin.String
open import Agda.Builtin.Equality

postulate n : Nat

t : primShowInteger (pos n) ≡ primShowInteger (pos n)
t = refl
