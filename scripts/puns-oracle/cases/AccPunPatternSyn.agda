{-# OPTIONS --hidden-argument-puns #-}
module AccPunPatternSyn where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data D : Set where
  c : {m n : Nat} → D

-- The pattern synonym's pun (ConcreteToAbstract.hs:2221).
pattern P n = c {n}

get : D → Nat
get (P n) = n

test : get (c {1} {2}) ≡ 2
test = refl
