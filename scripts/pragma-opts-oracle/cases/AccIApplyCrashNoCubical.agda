{-# OPTIONS -v tc.cover.iapply.confluence.crash:666 #-}
module AccIApplyCrashNoCubical where
-- Without --cubical checkIApplyConfluence_ returns before the crash point.
f : Set → Set
f x = x
