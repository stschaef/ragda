{-# OPTIONS --allow-unsolved-metas #-}
module HelperHoleAllowed where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

test : zero ≡ {!!}
test = refl
