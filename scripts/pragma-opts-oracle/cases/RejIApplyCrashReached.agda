{-# OPTIONS --cubical -v tc.cover.iapply.confluence.crash:666 #-}
module RejIApplyCrashReached where
-- checkIApplyConfluence_ runs for every function under --cubical, so agda
-- reaches the crash point (internal error).
f : Set → Set
f x = x
