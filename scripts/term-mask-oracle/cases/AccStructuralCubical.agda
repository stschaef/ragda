-- **The question this whole job exists to answer**: a `--cubical` file that
-- contains a *function definition* and reaches exit 0.
--
-- Before `setResultMask`/`argumentMasksForPath` were ported,
-- `TerminationPolicy::unreadable` turned `--without-K` — which `--cubical`
-- implies — into `CannotDecide`, i.e. exit 86, for every mutual block that
-- contained a definition.  Measured at the time: the identical file exited 0
-- without the flag and 86 with it.  If this row is OVER-REJECT, the cubical
-- bucket is still shut whatever the cubical machinery does.
{-# OPTIONS --cubical #-}
module AccStructuralCubical where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

plus : Nat → Nat → Nat
plus zero    m = m
plus (suc n) m = suc (plus n m)
