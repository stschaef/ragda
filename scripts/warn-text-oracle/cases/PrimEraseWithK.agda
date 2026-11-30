module PrimEraseWithK where

-- The twin of PrimEraseWithoutK: with K, primEraseEquality is fine.
open import Agda.Builtin.Equality

primitive
  primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
