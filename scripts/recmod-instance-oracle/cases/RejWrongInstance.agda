module RejWrongInstance where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D1 : Set where
  m1 : D1
data D2 : Set where
  m2 : D2

postulate
  instance
    C1 : C true  D1
    C2 : C false D2

-- Twin of `AccRightInstance`, one token apart (`m2` for `m1`).  The candidate
-- must be chosen by *type*: `m2 : D2` forces `C2`, hence `b := false` and
-- `p m2 : No`.  A build that took the first candidate in the table accepts
-- this at `Yes`.
bad : Yes
bad = p m2
