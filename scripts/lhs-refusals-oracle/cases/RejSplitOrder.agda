module RejSplitOrder where

-- test/Fail/Issue2964's shape.  `true` is matched at a type `A` that is only
-- `Bool` once `refl` is matched, so agda's case tree (the coverage checker's
-- split tree) splits on `x` before `refl`, and `test .fun Bool false x refl`
-- is stuck.  A left-to-right case tree splits on the `true` first and makes
-- the equation hold, accepting the `refl` agda rejects.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set₁ where
  field
    fun  : (A : Set) → A → Bool → A ≡ Bool → Bool
    rule : ∀ x → fun Bool false x refl ≡ false
open R

test : R
test .fun .Bool true true refl = true
test .fun _     _    _    _    = false
test .rule x = refl
