-- AccRecUpdateWhere's f, with the kept field's value claimed wrong.
module RejRecUpdateWhereGuess where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record S : Set where
  field
    a : Nat
    b : Bool

record T : Set where
  field
    a : Nat
    b : Nat

s : S
s = record { a = 1 ; b = true }

f : _
f = record s where
  a = 5

_ : S.b f ≡ false
_ = refl
