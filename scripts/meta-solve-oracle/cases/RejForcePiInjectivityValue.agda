-- AccForcePiInjectivity with the wrong sum.
module RejForcePiInjectivityValue where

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

_ : s ≡ 5
_ = refl
