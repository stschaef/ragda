{-# OPTIONS --allow-unsolved-metas #-}
-- Helper for OptApplyRefusedModule (not a row): ragda refuses this module
-- on its own (unsolved level constraints), agda accepts it.
open import Agda.Primitive

module FrUnsolvedMetas (A : Set1) where

meta : Level
meta = {!!}

module M (B : Set) where
  meta2 : Set meta
  meta2 = _
  module N (C D : meta2) where
    meta3 : meta2
    meta3 = Set
