{-# OPTIONS --without-K #-}
-- Without --safe the without-K warning is benign: accepted.  The Acc sibling
-- of RejSafeWithoutKErase, so that one cannot pass by refusing every
-- primEraseEquality under --without-K.
module AccWithoutKErase where

open import Agda.Builtin.Equality

primitive
  primEraseEquality : ∀ {a} {A : Set a} {x y : A} → x ≡ y → x ≡ y
