module RejNonCoveringUnquoteDeclNext where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x

-- The pragma covers its own unquoteDecl only, not the next one.
{-# NON_COVERING #-}
unquoteDecl f =
  bindTC (declareDef (vArg f) (pi (vArg (def (quote Bool) [])) (abs "_" (def (quote Bool) [])))) λ _ →
  defineFun f (clause [] (vArg (con (quote true) []) ∷ []) (con (quote false) []) ∷ [])

unquoteDecl g =
  bindTC (declareDef (vArg g) (pi (vArg (def (quote Bool) [])) (abs "_" (def (quote Bool) [])))) λ _ →
  defineFun g (clause [] (vArg (con (quote true) []) ∷ []) (con (quote false) []) ∷ [])
