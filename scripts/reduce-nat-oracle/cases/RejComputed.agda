module RejComputed where
open import Agda.Builtin.Nat
open import Agda.Builtin.Char
open import Agda.Builtin.String
open import Agda.Builtin.Equality
iter : Nat → Nat → Nat
iter zero    acc = acc
iter (suc n) acc = iter n (suc acc)
_ : primShowNat (iter 200 zero) ≡ "199"
_ = refl
