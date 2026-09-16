module RejAmbiguousInstance where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  instance
    C1 : C true D
    C2 : C true D

-- Twin of `AccDisambiguatedByResult`: here *both* candidates check, they are
-- distinct postulates and so not definitionally equal, and the application is
-- genuinely ambiguous.  A build that took the first candidate accepts this.
bad : Yes
bad = p mk
