-- fromNeg is applied to |n|, not n: `-3` is `fromNeg 3`.  With fromNeg a
-- plain function on Nat, `-3 ≡ 4` would hold only if the sign leaked.
module RejFromNegAbs where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

fromNeg : Nat → Nat
fromNeg n = suc n

{-# BUILTIN FROMNEG fromNeg #-}

thm : -3 ≡ 3
thm = refl
