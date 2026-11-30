module RejTacticInstanceAmbiguous where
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
  j : C 5
  j = record { val = 7 }

it : {{c : C 5}} → C 5
it {{c}} = c

test : C 5
test = it
