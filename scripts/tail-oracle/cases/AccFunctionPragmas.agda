module AccFunctionPragmas where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

double : Nat → Nat
double zero    = zero
double (suc n) = suc (suc (double n))

{-# STATIC double #-}
{-# INJECTIVE_FOR_INFERENCE double #-}
{-# NOT_PROJECTION_LIKE double #-}

postulate A : Set
{-# STATIC A #-}
{-# INJECTIVE_FOR_INFERENCE A #-}
{-# NOT_PROJECTION_LIKE A #-}

_ : double 2 ≡ 4
_ = refl
