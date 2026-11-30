-- The accepting twin of RejFromNegAbs: `-3` is `fromNeg 3` = 4.
module AccFromNegAbs where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

fromNeg : Nat → Nat
fromNeg n = suc n

{-# BUILTIN FROMNEG fromNeg #-}

thm : -3 ≡ 4
thm = refl
