module AccRewriteWhereModuleParam where
-- The rewrite path: a `where` under a `rewrite` clause in a parameterised
-- module.  `X` is `a`, so `X ≡ a` checks.
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

module _ (a b : Nat) where
  X : Nat
  X = a

  r : (p : b ≡ b) → Nat
  r p rewrite p = 0
    where
      chk : X ≡ a
      chk = refl
