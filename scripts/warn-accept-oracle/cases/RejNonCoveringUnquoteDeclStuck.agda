module RejNonCoveringUnquoteDeclStuck where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x

-- The pragma licenses the missing clause; it does not make it compute.
{-# NON_COVERING #-}
unquoteDecl f =
  bindTC (declareDef (vArg f) (pi (vArg (def (quote Bool) [])) (abs "_" (def (quote Bool) [])))) λ _ →
  defineFun f (clause [] (vArg (con (quote true) []) ∷ []) (con (quote false) []) ∷ [])

t : f false ≡ false
t = refl
