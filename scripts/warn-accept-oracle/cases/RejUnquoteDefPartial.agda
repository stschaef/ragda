module RejUnquoteDefPartial where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x

-- No pragma: the partial function an unquoteDef defines is a CoverageIssue.
f : Bool → Bool
unquoteDef f =
  defineFun f (clause [] (vArg (con (quote true) []) ∷ []) (con (quote false) []) ∷ [])

t : f true ≡ false
t = refl
