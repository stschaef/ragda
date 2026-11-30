module AccTacticModuleParam where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac : Term → TC ⊤
tac hole = unify hole (lit (nat 42))

-- test/Succeed/TacticModuleParam: a module telescope is LamNotPi
-- ModTelNotData (Rules/Term.hs:459), so the tactic is checked and kept as
-- the parameter's domTactic, and run where the parameter is inserted.
-- f is not injective, so unification cannot find n.
f : Nat → Nat
f zero    = 0
f (suc n) = 0

module Foo {@(tactic tac) n : Nat} where
  foo : Nat
  foo = f n

test : Nat
test = Foo.foo

_ : test ≡ f 42
_ = refl
