{-# OPTIONS --without-K #-}
-- tag: NotLeqSort
-- Issue3420-Identity's shape with --without-K itself: Set a ≤ Set fails.
module RejLargeIndexWithoutK where

open import Agda.Primitive

data _≡_ {a} {A : Set a} (x : A) : A → Set where
  refl : x ≡ x
