module B where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

module Ops (A : Set) (op : A → A → A) where
  sq : A → A
  sq x = op x x

module NatOps = Ops Nat _+_
