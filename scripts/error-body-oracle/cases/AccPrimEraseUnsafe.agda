{-# OPTIONS --without-K #-}
module AccPrimEraseUnsafe where

-- The twin: without --safe the warning is benign.
open import Agda.Builtin.Equality

primitive
  primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
