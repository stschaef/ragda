open import TopTelWithBase

-- Helper of the {Acc,Rej}TopTelWith rows (not a row itself): two copies made
-- in the middle of a top-level telescope, used from clauses with patterns,
-- a with-clause, and a with-clause of a `where` function.  a, b, c and every
-- value are Nat, so a copy applied to the wrong parameter still typechecks.
module TopTelWith
  (a : Nat) (open S a renaming (val to va))
  (b : Nat) (open S b renaming (val to vb))
  (c : Nat)
  where

pick : Bool → Nat → Nat
pick true  zero    = va
pick true  (suc m) = vb + m
pick false m with m
... | zero  = vb
... | suc k = helper k
  where
  helper : Nat → Nat
  helper j with j
  ... | zero  = va + c
  ... | suc _ = vb
