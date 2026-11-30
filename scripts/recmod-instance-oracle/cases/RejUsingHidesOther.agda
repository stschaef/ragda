module RejUsingHidesOther where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field
    p : A → T b
    q : A → T b

open C {{...}} using (p)

data D : Set where
  mk : D

postulate
  instance CD : C true D

-- The import directive on an `open R {{...}}` is the shape this port has twice
-- got wrong by *parsing* a restriction and not *applying* it.  `q` is not in
-- the `using` list, so it must not be in scope; dropping the directive makes
-- this a wrong accept and nothing else in the tree notices.
bad : Yes
bad = q mk
