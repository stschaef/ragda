{-# OPTIONS --cubical-compatible #-}
module BlockTCLib where

open import Agda.Builtin.Reflection public
open import Agda.Builtin.Unit public
open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public
open import Agda.Builtin.List public

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

first : {A : Set} → A → A → A
first x _ = x

-- Wait for the hole's type; at Nat answer `n`, otherwise fail.
byNat' : Nat → Term → TC ⊤
byNat' n hole = inferType hole >>= λ where
  (meta m _) → blockOnMeta m
  (def (quote Nat) []) → unify hole (lit (nat n))
  _ → typeError (strErr "byNat: not Nat" ∷ [])

macro
  byNat : Term → TC ⊤
  byNat = byNat' 5
