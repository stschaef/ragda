{-# OPTIONS --hidden-argument-puns #-}
module AccPunShadowsDefinition where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- A pun may name a defined function: only constructors and pattern
-- synonyms are InvalidPun.
g : Nat
g = 7

f : {m g : Nat} → Nat
f {g} = g

test : f {1} {2} ≡ 2
test = refl
