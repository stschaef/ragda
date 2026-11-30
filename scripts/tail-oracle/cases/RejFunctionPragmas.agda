module RejFunctionPragmas where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

double : Nat → Nat
double zero    = zero
double (suc n) = suc (suc (double n))

{-# STATIC double #-}
{-# INJECTIVE_FOR_INFERENCE double #-}
{-# NOT_PROJECTION_LIKE double #-}

_ : double 2 ≡ 3
_ = refl
