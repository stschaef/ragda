-- The expected type of the ambiguous constructor is a metavariable, so stage 2
-- has nothing to filter on.  Upstream tries the argument skeleton and then
-- `postponeTypeCheckingProblem`s; nothing ever unblocks it, and `agda` 2.9.0
-- reports the constructor as still ambiguous.  A port that "picked the first
-- alternative when the target says nothing" would accept this file, having
-- chosen `A.c` for a program with no meaning.
module RejBlockedTarget where

data A : Set where
  c : A

data B : Set where
  c : B

data Wrap : Set₁ where
  wrap : (X : Set) → X → Wrap

bad : Wrap
bad = wrap _ c
