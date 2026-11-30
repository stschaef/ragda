{-# OPTIONS --allow-unsolved-metas #-}
-- y's meta is solved to `A.i`, a where-level module-application copy whose
-- body is `f x`.
module RejOpenMetaWhereCopy where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
module Lib {b : Bool} where
  i : Bool
  i = b
f : Bool → Bool
f x = y
  where
  module A = Lib {b = f x}
  y : Bool
  y = _
  q : y ≡ A.i
  q = refl
