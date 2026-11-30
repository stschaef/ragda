{-# OPTIONS -v tc.proj.like.crash:1000 #-}
module AccCrashNotReached where
open import Agda.Builtin.Nat
f : Nat → Nat
f zero = zero
f (suc n) = f n
