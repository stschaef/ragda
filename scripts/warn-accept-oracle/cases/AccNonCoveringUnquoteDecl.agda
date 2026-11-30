module AccNonCoveringUnquoteDecl where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x

-- The pragma reaches the function the metaprogram defines: the scope checker
-- wraps the unquoteDecl in a mutual block that carries the flag.
{-# NON_COVERING #-}
unquoteDecl f =
  bindTC (declareDef (vArg f) (pi (vArg (def (quote Bool) [])) (abs "_" (def (quote Bool) [])))) λ _ →
  defineFun f (clause [] (vArg (con (quote true) []) ∷ []) (con (quote false) []) ∷ [])

t : f true ≡ false
t = refl
