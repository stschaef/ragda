-- AccWithRecordHiddenFieldLabel through `...`, which repeats the parent's
-- record pattern in the with-clause.
module AccWithEllipsisRecordHiddenField where

open import Agda.Builtin.Nat

record R : Set where
  constructor _,_
  field {len} : Nat
        val   : Nat

postulate
  P : Nat → Set
  mk : (n : Nat) → P n

f : R → (k : Nat) → P k
f record { len = m ; val = v } k
  with k
... | j = mk j
