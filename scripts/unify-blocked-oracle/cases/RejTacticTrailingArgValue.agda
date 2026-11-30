module RejTacticTrailingArgValue where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

nothing : Term → TC ⊤
nothing hole = returnTC _

record Foo : Set1 where
  field
    A : Set
    @(tactic nothing) {foo} : A → A
open Foo

F : Foo
F .A     = Bool
F .foo n = n

-- The clause really computes: it is the identity, not constantly false.
test : foo F true ≡ false
test = refl
