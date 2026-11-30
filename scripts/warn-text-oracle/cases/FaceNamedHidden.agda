{-# OPTIONS --cubical #-}
module FaceNamedHidden where

-- A face constraint pattern is always a plain visible argument: a name or a
-- hiding given to it is dropped with a warning (mergeEqualPs,
-- ConcreteToAbstract.hs:3735), under `when scope checking the left-hand
-- side`.  (test/Succeed/Issue4769.)
open import Agda.Primitive.Cubical

data S : Set where
  base : S

foo : ∀ i j → Partial _ S
foo i j (i = i0) {{name = (j = i1)}} = base

bar : ∀ i → Partial _ S
bar i {(i = i0)} = base
