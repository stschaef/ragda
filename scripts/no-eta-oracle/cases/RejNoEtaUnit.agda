{-# OPTIONS --no-eta-equality #-}
module RejNoEtaUnit where
open import Agda.Builtin.Equality

record ⊤ : Set where

test : (x y : ⊤) → x ≡ y
test x y = refl
