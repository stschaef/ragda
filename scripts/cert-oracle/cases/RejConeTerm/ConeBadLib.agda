module ConeBadLib where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

-- Not terminating: `agda` reports [TerminationIssue] here, and the module
-- that imports it must inherit that verdict.
loop : Nat → Nat
loop n = loop (suc n)
