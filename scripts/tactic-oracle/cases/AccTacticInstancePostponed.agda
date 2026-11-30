module AccTacticInstancePostponed where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record C (n : Nat) : Set where
  field val : Nat
open C {{...}}

zeroTac : Term → TC ⊤
zeroTac h = unify h (lit (nat 0))

instance
  i : {@(tactic zeroTac) n : Nat} → C n
  i {n} = record { val = n }

it : {{c : C 0}} → C 0
it {{c}} = c

test : C 0
test = it
