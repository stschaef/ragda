module RejFalseInstance where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  instance CD : C false D

-- Twin of `AccOpenInstance`, one token apart (`false` for `true`).  The only
-- instance in scope fixes `b := false`, so `p mk : No` and the ascription to
-- `Yes` must fail.  A build that solved the instance argument by eta-expanding
-- the record -- or that left `b` an unconstrained metavariable and then
-- guessed -- accepts this.
bad : Yes
bad = p mk
