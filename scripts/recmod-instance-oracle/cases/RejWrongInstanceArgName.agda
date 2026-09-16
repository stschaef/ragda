module RejWrongInstanceArgName where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  CD : C true D

-- Twin of `AccNamedInstanceArg`: the binder `instFinal` inserts is named `r`,
-- not `q`.
bad : Yes
bad = p {{q = CD}} mk
