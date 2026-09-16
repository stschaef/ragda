-- The same reclassification, over a definition that does *not* terminate.
-- `agda` 2.9.0 rejects with `[TerminationIssue]`.  The termination checker runs
-- while the definition is still a `Defn::Function`, i.e. before the pragma
-- rewrites it, so the rejection must survive the arrival of
-- `PrimitiveData::covered`: a flag that says the *coverage* check ran must not
-- be read as saying anything about termination.
module RejBuiltinPrimTerm where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
{-# BUILTIN NATURAL Nat #-}

_+_ : Nat → Nat → Nat
zero  + m = zero + m
suc n + m = suc (n + m)
{-# BUILTIN NATPLUS _+_ #-}
