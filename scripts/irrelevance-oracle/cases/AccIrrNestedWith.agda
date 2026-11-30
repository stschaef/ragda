-- A nested `with` in an irrelevant definition: the inner with-function's
-- clauses still see the irrelevant judgement.
module AccIrrNestedWith where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

postulate
  .a : Nat

.w : Bool → Bool → Nat
w x y with x
... | true with y
...   | true = a
...   | false = zero
w x y | false = a
