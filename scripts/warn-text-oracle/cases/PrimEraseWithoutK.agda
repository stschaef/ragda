{-# OPTIONS --without-K #-}
module PrimEraseWithoutK where

-- WithoutKFlagPrimEraseEquality is raised by the primitive's own
-- implementation, under `CheckPrimitive`: at the declaration's range, with
-- the frame that prints the declared type.
open import Agda.Builtin.Equality

primitive
  primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
