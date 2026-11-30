{-# OPTIONS --exact-split #-}
module AccCatchallExactSplit where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
eq : Bool → Bool → Bool
eq true true = true
{-# CATCHALL #-}
eq _ _ = false
_ : eq false true ≡ false
_ = refl
