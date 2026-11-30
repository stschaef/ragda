-- tcUnify's inferExpr of a bare constructor (`con c []`) goes through
-- checkExpr' against a fresh type meta (Rules/Application.hs:255, defOrVar
-- excludes constructors), which inserts the hidden telescope.
module AccUnifyNullaryCon where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality

data D : {n : Nat} → Nat → Set where
  c : {n : Nat} → D {n} (suc n)

macro
  m : Term → TC ⊤
  m hole = unify (con (quote c) []) hole

x : D {3} 4
x = m

p : x ≡ c {3}
p = refl
