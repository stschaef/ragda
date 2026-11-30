module AccWithWhere where

-- test/Succeed/Issue2775's shape: a `with` expression may use the clause's
-- `where` block.
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : Nat → Nat
f x with g x where
  g : Nat → Nat
  g n = suc n
f x | y = y

t : f 1 ≡ 2
t = refl
