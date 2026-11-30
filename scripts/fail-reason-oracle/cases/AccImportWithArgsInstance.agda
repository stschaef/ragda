module AccImportWithArgsInstance where
-- An instance reached through `open import M es` is the copy at `es`.
-- Helper: FrInstMod.agda.

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

open import FrInstMod Bool true

it : {B : Set} {{h : Has B}} -> B
it {{h}} = get h

_ : it == true
_ = refl
