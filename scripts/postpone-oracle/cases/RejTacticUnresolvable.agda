module RejTacticUnresolvable where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)

data A : Set where
  c : A
  k : Nat → A
data B : Set where
  c : B
  k : Bool → B
  d : B

sel : {X : Set} → X → X → X
sel x _ = x

one : {X : Set} → X → Nat
one _ = 0

-- The hole's type is never fixed, so neither is `c`: agda reports the
-- postponed tactic and disambiguation as UnsolvedConstraints.
macro
  fill : Term → Term → TC ⊤
  fill t hole = unify hole t

x : B
x = sel (fill c) d
