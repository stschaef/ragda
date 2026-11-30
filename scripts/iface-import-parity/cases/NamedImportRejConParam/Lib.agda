module Lib where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Every place a name of an imported definition is matched by an importer:
-- data parameters, constructor arguments, record fields and the record
-- constructor's binders, module parameters, generalised variables, and
-- named domains whose name differs from their binder.

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  cons : {n : Nat} (hd : A) (tl : Vec A n) → Vec A (suc n)

record Pair (A : Set) (B : Set) : Set where
  constructor mk
  field
    fst : A
    snd : B
open Pair public

module Par {X : Set} (dflt : X) where
  pick : {which : Nat} → X
  pick = dflt

variable
  Gen : Set

idG : Gen → Gen
idG g = g

h : {p = q : Nat} {r = s : Nat} → Nat
h {p = q} {r = s} = q + s

