module AccThreeParams where

open import Prelude

record C (b : Bool) (A : Set) (B : Set) : Set where
  field p : A → B → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  instance CD : C true D D

-- `instFinal` rewrites the **last** entry of the record module's section --
-- the record value -- and leaves the three parameters alone.  A build that
-- reached for entry 0, or for a fixed index, makes `b`, `A` or `B` the
-- instance binder and this row stops type checking.
ok : Yes
ok = p mk mk
