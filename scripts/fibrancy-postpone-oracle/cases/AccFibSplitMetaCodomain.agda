{-# OPTIONS --cubical #-}
module AccFibSplitMetaCodomain where

-- test/Succeed/Issue4899: the split on `unit` is postponed until `g`
-- solves the codomain to the (fibrant) `x ≡ x`.
open import Agda.Builtin.Equality

data Unit : Set where
  unit : Unit

f : (x : Unit) → _
g : (x : Unit) → x ≡ x

f unit = refl
g x = f x
