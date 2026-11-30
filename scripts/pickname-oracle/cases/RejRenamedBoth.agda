module RejRenamedBoth where
-- This module and an import (HelperRenamed) both write Nat as Hombre.  The
-- occurrence pickName reads is this module's own, so agda says "h", not "n".
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.String
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)
open import HelperRenamed
macro
  m : Name → Term → TC _
  m f hole = do
     ty ← getType f
     ty ← normalise ty
     quoteTC ty >>= unify hole
infix 0 _∋_
_∋_ : (A : Set) → A → A
A ∋ x = x
binderName : Term → String
binderName (pi _ (abs x _)) = x
binderName _                = "(no binder)"
f₁ : N₁.Hombre → Nat
f₁ x = x
_ = binderName (m f₁) ≡ "n" ∋ refl
