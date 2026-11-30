-- forcePiUsingInjectivity (Injectivity.hs:499, Rules/Application.hs:662):
-- `sum _ 1 2 3` applies `sum _ 1 : N-ary _ Nat` to more arguments; the
-- only clause of N-ary with a Pi head is `suc`, so inversion solves the
-- meta one `suc` per argument.  test/Succeed/ImprovedInjectivity.
module AccForcePiInjectivity where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

N-ary : Nat → Set → Set
N-ary zero    A = A
N-ary (suc n) A = A → N-ary n A

sum : (n : Nat) → Nat → N-ary n Nat
sum zero    m = m
sum (suc n) m = λ p → sum n (m + p)

s : Nat
s = sum _ 1 2 3

_ : s ≡ 6
_ = refl
