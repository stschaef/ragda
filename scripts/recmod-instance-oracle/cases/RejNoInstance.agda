module RejNoInstance where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  CD : C true D

-- `CD` is not declared `instance`, so nothing can solve the argument.  A build
-- that filled the record value in by eta-expansion, or that left the binder
-- hidden-and-inserted rather than instance, accepts this.
bad : Yes
bad = p mk
