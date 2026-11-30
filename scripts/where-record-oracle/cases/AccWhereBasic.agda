-- The baseline: does a `where` block reach exit 0 at all?  Read the `Rej*`
-- rows with this one or not at all -- a port that refuses every `where` block
-- passes every must-fail in this suite.
module AccWhereBasic where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat
f x = y
  where
    y : Nat
    y = x

-- Two clauses, each with its own block.  The two blocks are two *different*
-- modules, and each one's telescope is its own clause's pattern variables.
g : Nat → Nat
g zero    = a
  where
    a : Nat
    a = zero
g (suc n) = b
  where
    b : Nat
    b = n
