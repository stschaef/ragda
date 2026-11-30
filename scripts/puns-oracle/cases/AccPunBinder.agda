{-# OPTIONS --hidden-argument-puns #-}
module AccPunBinder where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  constructor mk
  field {a b} : Nat

-- A pattern binder in a lambda (ConcreteToAbstract.hs:1251).
f : R → Nat
f = λ (mk {b}) → b

test : f (mk {1} {2}) ≡ 2
test = refl
