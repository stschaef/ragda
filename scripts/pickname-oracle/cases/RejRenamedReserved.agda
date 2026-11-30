module RejRenamedReserved where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.String
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)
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
f : N₁.Hombre → Nat
f x = x
_ = binderName (m f) ≡ "pickName-of-a-renamed-name" ∋ refl
