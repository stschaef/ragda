module RejRewriteModuleParam where
-- `rewrite` with a module-defined name in the goal: `X` is `a`.
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (a b : Nat) where
  X : Nat
  X = a

  r : (p : b ≡ b) → X ≡ b
  r p rewrite p = refl
