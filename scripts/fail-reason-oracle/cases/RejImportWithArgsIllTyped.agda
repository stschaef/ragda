module RejImportWithArgsIllTyped where
-- tag: UnequalTypes
-- The arguments are checked: `true` is not a `Set`.

data Bool : Set where
  true false : Bool

open import FrParamMod true true
