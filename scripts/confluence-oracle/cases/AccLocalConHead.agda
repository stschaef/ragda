{-# OPTIONS --rewriting --local-confluence-check #-}
-- Rules whose head is a constructor (makeHead's Constructor arm): pred and
-- suc cancel, and the critical pairs pred (suc (pred x)) and
-- suc (pred (suc x)) join.
module AccLocalConHead where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data Z : Set where
  zero : Z
  pred suc : Z → Z
postulate
  pred-suc : (x : Z) → pred (suc x) ≡ x
  suc-pred : (x : Z) → suc (pred x) ≡ x
{-# REWRITE pred-suc suc-pred #-}
t : (x : Z) → suc (pred (suc x)) ≡ suc x
t x = refl
