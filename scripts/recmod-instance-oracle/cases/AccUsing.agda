module AccUsing where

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

ok : Yes
ok = p mk
