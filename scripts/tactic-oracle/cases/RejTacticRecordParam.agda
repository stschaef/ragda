module RejTacticRecordParam where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac : Term → TC ⊤
tac hole = unify hole (lit (nat 42))

record R {@(tactic tac) n : Nat} : Set where
  constructor c

r41 : R {41}
r41 = c

-- R is R {42}: the tactic, not unification with R {41}, fills the parameter.
r : R
r = r41
