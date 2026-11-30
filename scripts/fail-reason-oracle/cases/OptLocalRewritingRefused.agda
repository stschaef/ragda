{-# OPTIONS --local-rewriting #-}
module OptLocalRewritingRefused where
-- tag: UnequalTerms

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module _ (f : Nat → Nat) (@rewrite p : f 0 ≡ 1) where
  q : f 0 ≡ 2
  q = refl
