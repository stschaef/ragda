{-# OPTIONS --hidden-argument-puns #-}
module AccPunUsing where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record S : Set where
  constructor mk
  field {a b} : Nat

-- A `using` pattern (toAbsPat, ConcreteToAbstract.hs:3577).
f : S → Nat
f s using mk {b} ← s = b

test : f (mk {1} {2}) ≡ 2
test = refl
