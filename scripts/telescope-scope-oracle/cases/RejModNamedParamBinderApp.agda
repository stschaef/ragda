module RejModNamedParamBinderApp where

open import Agda.Builtin.Nat

module Named {A : Set} {B = X : Set} where
  postulate H : X → A

h : Nat → Nat
h = Named.H {A = Nat} {X = Nat}
