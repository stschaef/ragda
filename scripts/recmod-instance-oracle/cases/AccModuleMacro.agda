module AccModuleMacro where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

module MC = C {{...}}

data D : Set where
  mk : D

postulate
  instance CD : C true D

-- The `module M = R {{...}}` spelling, which the parser does *not* route
-- through `open`: it reaches `checkSectionApplication'` as an
-- `A.RecordModuleInstance` in its own right.
ok : Yes
ok = MC.p mk
