-- The same reclassification, over a definition that does not cover.  `agda`
-- 2.9.0 rejects with `[CoverageIssue]`.  `compile_definition` never writes a
-- case tree for a clause list the coverage checker answered `Incomplete` on, so
-- `PrimitiveData::covered` is never set here and the pragma cannot launder it.
module RejBuiltinPrimCover where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
{-# BUILTIN NATURAL Nat #-}

_+_ : Nat → Nat → Nat
zero + m = m
{-# BUILTIN NATPLUS _+_ #-}
