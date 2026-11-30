module RejTacticExplicitIgnored where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac42 : Term → TC ⊤
tac42 hole = unify hole (lit (nat 42))

-- On an explicit binder the tactic is dropped (UselessTactic), so the `_`
-- below stays an unsolved meta: agda rejects.  Running the tactic anyway
-- would accept.
bar : (@(tactic tac42) n : Nat) → Nat
bar n = n

x : Nat
x = bar _
