module AccTacticFieldExplicit where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.String
open import Agda.Builtin.Equality

fiveTac : Term → TC ⊤
fiveTac h = unify h (lit (nat 5))

badTac : Term → TC ⊤
badTac h = unify h (lit (string "x"))

record R : Set where
  constructor mk
  field
    @(tactic fiveTac) n : Nat
    m : Nat
open R

c : R
c = mk 7 2
t : n c ≡ 7
t = refl
