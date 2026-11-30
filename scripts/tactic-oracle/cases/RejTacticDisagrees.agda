module RejTacticDisagrees where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

tac4 : Term → TC ⊤
tac4 hole = unify hole (lit (nat 4))

f : {@(tactic tac4) n : Nat} → n ≡ 3 → Nat
f {n} _ = n

-- The tactic fixes the hidden argument to 4, so `refl : 4 ≡ 3` fails.
x : Nat
x = f refl
