{-# OPTIONS --allow-incomplete-matches #-}
-- `--allow-incomplete-matches` (Options/Base.hs:819, Coverage.hs:207-212):
-- no CoverageIssue is recorded, the partial definitions are accepted and
-- listed (iPartialDefs), and their image is written; the missing case is
-- stuck for an importer, warm exactly as cold.
module Lib where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data Unit : Set where
  tt : Unit

H : Bool → Set
H true = Unit

h : Nat → Nat
h zero = zero
