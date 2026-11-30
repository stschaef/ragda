{-# OPTIONS --local-rewriting #-}
module LocalRewrite where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module _ (A : Set) (a b : A) (@rewrite p : a ≡ b) where
  q : a ≡ b
  q = refl
