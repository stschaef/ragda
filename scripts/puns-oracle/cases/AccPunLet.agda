{-# OPTIONS --hidden-argument-puns #-}
module AccPunLet where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  constructor mk
  field {a b} : Nat

-- The let pattern's pun goes through expandPunsOpt (ConcreteToAbstract.hs:1752).
f : R → Nat
f r = let mk {b} = r in b

test : f (mk {1} {2}) ≡ 2
test = refl
