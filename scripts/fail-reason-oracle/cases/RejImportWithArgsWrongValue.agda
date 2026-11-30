module RejImportWithArgsWrongValue where
-- tag: UnequalTerms
-- `pick` is `true` here, not `false`.

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

open import FrParamMod Bool true

_ : pick == false
_ = refl
