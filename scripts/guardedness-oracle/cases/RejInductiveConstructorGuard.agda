-- A recursive call guarded by a **non-coinductive** constructor.
--
-- `constructor c ind args` (`TermCheck.hs:860`) multiplies the guardedness by
-- `Order.lt` only when `ind` is `CoInductive`; an `Inductive` constructor
-- merely *preserves* it.  `suc` is a data constructor, so `bad = suc bad` has
-- an `Le` corner and an empty diagonal, and must be rejected however the flag
-- is set.
--
-- This is the case that catches a port which decided "under a constructor"
-- was good enough, i.e. which took the `CoInductive` branch on
-- `DataOrRecord::IsData`.  `T true = Unit; T false = Empty` is not needed to
-- show the harm: `bad : Nat` accepted here is a diverging closed term at an
-- inductive type, which is already an inconsistency.
{-# OPTIONS --guardedness #-}
module RejInductiveConstructorGuard where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

bad : Nat
bad = suc bad
