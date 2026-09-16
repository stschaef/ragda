module RejModuleNotParameterised where

open import Prelude

postulate
  A : Set
  a : A

record B : Set where
  constructor mkB
  field bA : A

b : B
b = mkB a

module C = B b

-- `test/Fail/InstanceArgumentsModNotParameterised` in shape: `C` is a
-- *saturated* copy of a record module, so its section is empty and upstream
-- raises `[ModuleArityMismatch]`.  This is also the row that fixed the
-- ordering of `refuse_short_record_section` against the emptiness test -- with
-- the assertion first it was an exit 86 instead, i.e. a correct rejection
-- replaced by an honest-looking gap.
open C {{...}}
