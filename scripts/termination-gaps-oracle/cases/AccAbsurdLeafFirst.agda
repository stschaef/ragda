-- The neighbour of `RejAbsurdLeafFirst`: an absurd clause first, and the
-- clauses at the *other* leaves still compute.  A port that made every leaf
-- reached by an absurd clause `Fail`, or that took the absurd clause's leaf
-- for the whole tree, rejects this.
module AccAbsurdLeafFirst where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where
record ⊤ : Set where
  constructor tt

T : Bool → Set
T true  = ⊤
T false = ⊥

g : (b : Bool) → T b → Nat
g false ()
g true  y = 1

test : g true tt ≡ 1
test = refl

-- A catch-all after the absurd clause: the `true` leaf holds only it.
h : (b : Bool) → T b → Nat
h false ()
h x     y = 2

test′ : h true tt ≡ 2
test′ = refl
