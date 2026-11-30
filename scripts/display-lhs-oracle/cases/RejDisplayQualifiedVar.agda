module RejDisplayQualifiedVar where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  g : Nat → Nat

f : Nat → Nat
f n = g (h zero) module f-m where
  h : Nat → Nat
  h m = n
{-# DISPLAY g (f-m.h x u) = f u #-}

open import Agda.Builtin.Equality

bad : g zero ≡ g (suc zero)
bad = refl
