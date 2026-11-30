{-# OPTIONS --cubical -v tc.cover.iapply.confluence.crash:666 #-}
-- Under --cubical checkIApplyConfluence_ reaches its __CRASH_WHEN__
-- (IApplyConfluence.hs:52) for every function: agda fails.
module RejIApplyCrashCubical where
open import Agda.Builtin.Nat
id : Nat → Nat
id zero    = zero
id (suc x) = suc (id x)
