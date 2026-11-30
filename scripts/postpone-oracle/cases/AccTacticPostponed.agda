module AccTacticPostponed where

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

if_then_else_ : {X : Set} → Bool → X → X → X
if true then a else _ = a
if false then _ else b = b

macro
  fill : Term → Term → TC ⊤
  fill t hole = unify hole t

  isAc : Term → Term → TC ⊤
  isAc (con f []) hole =
    unify hole (if primQNameEquality f (quote A.c) then con (quote true) [] else con (quote false) [])
  isAc _ hole = typeError (strErr "not a constructor" ∷ [])

pair : {X : Set} → Bool → X → X → Bool
pair b _ _ = b

-- PostponeTactic's shape: the macro's argument is a postponed quoteTerm of
-- an ambiguous constructor; `x : B` fixes it, and the tactic is re-run.
x : B
x = let z = c in sel (fill z) z
