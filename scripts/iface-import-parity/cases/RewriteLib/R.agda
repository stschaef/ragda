{-# OPTIONS --rewriting #-}
-- A rewrite rule declared in an imported module: its importer sees it
-- through the module's image (the rule is part of the interface).
module R where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  f : Nat → Nat
  f-zero : f zero ≡ 5
{-# REWRITE f-zero #-}
