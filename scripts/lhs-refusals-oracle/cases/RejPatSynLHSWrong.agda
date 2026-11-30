module RejPatSynLHSWrong where

-- If `two` expanded to the wrong constructor tower, `isTwo 1` could compute
-- to true.

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern two = suc (suc zero)

isTwo : Nat → Bool
isTwo two = true
isTwo _   = false

t : isTwo 1 ≡ true
t = refl
