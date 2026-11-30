module RejTacticModuleParam where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac : Term → TC ⊤
tac hole = unify hole (lit (nat 42))

module Foo {@(tactic tac) n : Nat} where
  foo : Nat
  foo = n

-- The tactic decides n, not unification: with the attribute dropped this
-- is solved by n := 41.
_ : Foo.foo ≡ 41
_ = refl
