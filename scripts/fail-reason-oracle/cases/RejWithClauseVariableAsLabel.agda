-- The with-clause names the hidden argument after the parent's variable, not
-- its label: the with-function's domain is still labelled len, so {m = m}
-- does not fit.
-- tag: WrongHidingInLHS
module RejWithClauseVariableAsLabel where

open import Agda.Builtin.Nat

postulate
  P : Nat → Set
  mk : (n : Nat) → P n

f : {len : Nat} → (k : Nat) → P k
f {len = m} k
  with k
f {m = m} k | j = mk j
