module AccImportWithArgs where
-- `open import M es` applies M to es (impStm/appStm,
-- ConcreteToAbstract.hs:2118-2140): `pick` is the copy at the arguments,
-- pinned by refl.  ragda used to drop `es`.

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

open import FrParamMod Bool true

_ : pick == true
_ = refl

import FrParamMod Bool false as F

_ : F.pick == false
_ = refl
