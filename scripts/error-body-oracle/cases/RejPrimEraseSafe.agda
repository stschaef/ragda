{-# OPTIONS --safe --without-K #-}
module RejPrimEraseSafe where

-- SafeFlagWithoutKFlagPrimEraseEquality is an error warning raised by the
-- primitive itself: printed at the declaration, with the CheckPrimitive
-- frame.  (test/Fail/UnsafePrimEraseEquality.)
open import Agda.Builtin.Equality

primitive
  primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
