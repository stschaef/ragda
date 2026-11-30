module AccRightInstance where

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

ok : Yes
ok = p m1
