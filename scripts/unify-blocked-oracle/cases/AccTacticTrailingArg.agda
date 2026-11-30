module AccTacticTrailingArg where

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

-- The clause has a user argument past the @tactic field, so the coverage
-- checker must insert it (insertTrailingArgs True, Coverage.hs:585, #5712).
F : Foo
F .A     = Bool
F .foo n = n

test : foo F true ≡ true
test = refl

test2 : (λ b → foo F b) ≡ λ b → b
test2 = refl
