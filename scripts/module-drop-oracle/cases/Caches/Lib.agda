{-# OPTIONS --prop #-}
-- A cone module whose check fills the type checker's side tables: an
-- eta-equality record, a Prop-valued datatype, extended lambdas, an
-- instance, a with-function and a parameterised module application.
module Lib where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  inductive
  eta-equality
  constructor mk
  field n : Nat
open R public

data P : Prop where
  p : P

f : Nat → Nat
f = λ { zero → 1 ; (suc n) → n }

g : Bool → Nat → Nat
g = λ { true n → n ; false _ → zero }

record Wrap (X : Set) : Set where
  field unwrap : X
open Wrap {{...}} public

instance
  wrapNat : Wrap Nat
  wrapNat = record { unwrap = 3 }

h : Nat → Bool
h n with n
... | zero = true
... | suc _ = false

module M (k : Nat) where
  add : Nat → Nat
  add m = k + m

module M2 = M 2
