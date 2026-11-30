module OptApplyRefusedModule where
-- tag: UnequalTerms
-- Fail/Issue964: applying a module whose checking ragda refused must be
-- refused, not read as an empty section (ModuleArityMismatch).

open import Agda.Primitive

data _==_ {a : Level} {A : Set a} (x : A) : A -> Set a where
  refl : x == x

postulate something : Set1

open import FrUnsolvedMetas something

test = M.N.meta3

shouldFail : _==_ {A = Level} meta (lsuc (lsuc lzero))
shouldFail = refl
