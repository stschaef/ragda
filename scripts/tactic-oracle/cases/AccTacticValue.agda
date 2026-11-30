module AccTacticValue where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac42 : Term → TC ⊤
tac42 hole = unify hole (lit (nat 42))

f : {@(tactic tac42) n : Nat} → Nat
f {n} = n

-- The omitted hidden argument is the tactic's answer.
_ : f ≡ 42
_ = refl
