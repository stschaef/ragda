-- As RejRenamedImported, but this module respells Nat as well (as Zahl), so
-- the imported occurrence and this module's own both carry a respelling.
-- agda names the binder from the image's occurrence ("n"), never from this
-- module's spelling: an image's spelling slot read as one of this module's
-- would answer "z".
module RejRenamedImportedRespelled where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.String
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₂ renaming (Nat to Zahl)
open import HelperRenamed
g : N₂.Zahl → Nat
g x = x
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
_ = binderName (m f) ≡ "z" ∋ refl
