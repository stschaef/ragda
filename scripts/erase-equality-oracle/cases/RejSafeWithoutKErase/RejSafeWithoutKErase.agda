{-# OPTIONS --safe --without-K #-}
-- test/Fail/UnsafePrimEraseEquality.agda with the flags in the pragma:
-- [SafeFlagWithoutKFlagPrimEraseEquality].
module RejSafeWithoutKErase where

open import Agda.Builtin.Equality

primitive
  primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
