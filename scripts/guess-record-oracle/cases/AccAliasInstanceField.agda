-- An alias `_ = record { … }` at a guessed record type whose field takes an
-- instance argument: checkDontExpandLast leaves ExpandLast on for a
-- non-application (Rules/Term.hs:1924), so the field gets its instance
-- lambda and `auto` finds A (Succeed/Issue7805b's shape).
module AccAliasInstanceField where

open import Agda.Builtin.Nat

auto : {X : Set} ⦃ _ : X ⦄ → X
auto ⦃ x ⦄ = x

record X : Set₁ where
  field it : ⦃ A : Nat ⦄ → Nat

_ = record { it = auto + 1 }
