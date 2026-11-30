module AccNonCoveringUnquoteDef where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x

-- The pragma on the signature covers the unquoteDef of the same block.
{-# NON_COVERING #-}
f : Bool → Bool
unquoteDef f =
  defineFun f (clause [] (vArg (con (quote true) []) ∷ []) (con (quote false) []) ∷ [])

t : f true ≡ false
t = refl
