module AccMeasureFine where
open import Agda.Builtin.Nat
{-# MEASURE n #-}
f : Nat → Nat
f zero = zero
f (suc n) = f n
