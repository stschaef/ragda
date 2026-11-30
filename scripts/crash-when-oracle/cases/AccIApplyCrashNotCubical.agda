{-# OPTIONS -v tc.cover.iapply.confluence.crash:666 #-}
-- Without --cubical the crash point is never reached
-- (Succeed/CheckIApplyConfluenceOnlyWhenCubical).
module AccIApplyCrashNotCubical where
open import Agda.Builtin.Nat
id : Nat → Nat
id zero    = zero
id (suc x) = suc (id x)
