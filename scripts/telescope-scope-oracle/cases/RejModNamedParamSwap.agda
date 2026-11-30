module RejModNamedParamSwap where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

module Named {A : Set} {B = X : Set} where
  postulate H : X → A

-- H : X → A with A = Nat, X = Bool, so this type is the wrong way round.
h : Nat → Bool
h = Named.H {A = Nat} {B = Bool}
