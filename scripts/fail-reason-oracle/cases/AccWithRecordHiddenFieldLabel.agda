-- Data.Vec.Bounded.Base's padLeft, minimised: a record pattern naming the
-- hidden field, and a with-clause repeating it.  The with-function's domain
-- keeps the field name as its label (forceName), so {len = m} still fits.
module AccWithRecordHiddenFieldLabel where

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
f record { len = m ; val = v } k | j = mk j
