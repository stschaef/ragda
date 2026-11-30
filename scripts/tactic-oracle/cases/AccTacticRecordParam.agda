module AccTacticRecordParam where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac : Term → TC ⊤
tac hole = unify hole (lit (nat 42))

-- test/Succeed/TacticDataRecordParam: a record's parameter keeps its tactic.
record R {@(tactic tac) n : Nat} : Set where
  constructor c

r42 : R {42}
r42 = c

r : R
r = r42
