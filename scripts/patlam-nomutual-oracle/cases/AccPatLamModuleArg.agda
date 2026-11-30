module AccPatLamModuleArg where

open import Agda.Builtin.Nat

module M (f : Nat → Nat) where
  g : Nat → Nat
  g = f

-- A pattern-matching lambda as a module-application argument (outside any
-- mutual block: currentOrFreshMutualBlock's fresh half).
open M (λ { zero → zero ; (suc n) → suc n })
