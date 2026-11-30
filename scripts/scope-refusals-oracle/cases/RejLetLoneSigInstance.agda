module RejLetLoneSigInstance where
open import Agda.Builtin.Nat
record Foo (A : Set) : Set where
  field foo : A
open Foo {{ ... }}
test : Nat → Nat
test ignored =
  let
    instance x : Foo Nat
  in foo
