-- AccCycle's must-fail twin: `n =?= suc (p n)` is NOT a cycle, because the
-- occurrence of `n` is under the postulate `p` (weakly rigid, not strongly
-- rigid), and nothing rules out `p n` reducing to a predecessor of `n`.
-- Upstream is stuck on `e1` and rejects; a Cycle that ignored rigidity would
-- drop `e1` and accept.
module RejCycleUnderDef where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

postulate p : Nat -> Nat

data E : Nat -> Nat -> Set where
  e1 : (n : Nat) -> E n n
  e2 : (m k : Nat) -> E m (suc k)

f : (n : Nat) -> E n (suc (p n)) -> Bool
f n (e2 .n .(p n)) = true
