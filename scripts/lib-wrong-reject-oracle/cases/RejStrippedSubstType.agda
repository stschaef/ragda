-- Twin of AccStrippedSubst: the goal mentions the outer with-variable at
-- its refined constructor.  In the nested clause `c` is `a`, which the
-- parent clause refined to `zero`; the body proves `T zero` only through
-- that, and `d` (= b) does not.
module RejStrippedSubstType where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data T : Nat → Set where
  tz : T zero

f : (a b : Nat) → T a → T b
f a b t with a
f a b t | zero with b
f c d t | zero | k = t
f a b t | suc n with b
f c d t | suc n | k = t
