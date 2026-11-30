{-# OPTIONS --hidden-argument-puns #-}
module AccPunParenIsNotPun where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- `{(n)}` is not a pun (ConcreteToAbstract.hs:3651): positional.
f : {m n : Nat} → Nat
f {(n)} = n

test : f {1} {2} ≡ 1
test = refl
