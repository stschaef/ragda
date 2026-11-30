module AccAmbigByArgs where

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

-- The target X is unconstrained: disambiguateByArgs picks A.k from the
-- argument skeleton (n : Nat), which solves X := A.
f : Nat → Nat
f n = one (k n)
