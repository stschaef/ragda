{-# OPTIONS --without-K #-}
-- Under --without-K, fitsIn runs usableAtModality' on the constructor type
-- while its argument type is still a meta; upstream files UsableAtModality
-- and a later member of the mutual block solves the meta (_ := Nat).
module AccUsableModPostponed where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

mutual
  data D : Set where
    c : _ → D

  f : D → Nat
  f (c n) = n

pin : f (c 3) ≡ 3
pin = refl
