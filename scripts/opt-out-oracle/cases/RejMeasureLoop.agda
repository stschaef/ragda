module RejMeasureLoop where
open import Agda.Builtin.Nat
{-# MEASURE n #-}
f : Nat → Nat
f n = f n
