module AccModNamedParam where

-- test/Succeed/Issue952's module-telescope rows: a label written in a module
-- header is what a named argument matches, in an application and in `open`.
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

module Named {A : Set} {B = X : Set} where
  postulate H : X → A

h : Bool → Nat
h = Named.H {A = Nat} {B = Bool}

open Named {A = Nat} {B = Bool}

hh : Bool → Nat
hh = H
