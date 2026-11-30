module AccRenamedImported where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.String
open import Agda.Builtin.Nat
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
_ = binderName (m f) ≡ "n" ∋ refl
