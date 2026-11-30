module RejCatchallNoReduce where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
eq : Bool → Bool → Bool
eq true true = true
{-# CATCHALL #-}
eq _ _ = false
_ : (b : Bool) → eq b true ≡ false
_ = λ b → refl
