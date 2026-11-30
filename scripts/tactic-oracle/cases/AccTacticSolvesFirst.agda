module AccTacticSolvesFirst where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac3 : Term → TC ⊤
tac3 hole = unify hole (lit (nat 3))

f : {@(tactic tac3) n : Nat} → n ≡ 3 → Nat
f {n} _ = n

-- The tactic's answer agrees with what the explicit argument needs.
x : Nat
x = f refl

_ : x ≡ 3
_ = refl
