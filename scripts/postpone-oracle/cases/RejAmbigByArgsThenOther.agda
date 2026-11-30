module RejAmbigByArgsThenOther where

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

-- disambiguateByArgs decides A.k now; the later B argument is then a type
-- error. Postponing instead would resolve k against B and accept.
f : Nat → B → B
f n b = sel (k n) b
