{-# OPTIONS --hidden-argument-puns #-}
module AccPunWith where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : {m n : Nat} → Nat → Nat
f {n} k with k
... | zero = n
... | suc _ = n

test : f {1} {2} 0 ≡ 2
test = refl
