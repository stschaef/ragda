module FmtBase where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Unit public
open import Agda.Builtin.List public
open import Agda.Builtin.String public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Reflection public

-- `unquoteDecl s = defFmt s ps` defines `s : String` as the string
-- formatErrorParts makes of ps.
defFmt : Name → List ErrorPart → TC ⊤
defFmt s ps =
  bindTC (declareDef (arg (arg-info visible (modality relevant quantity-ω)) s) (def (quote String) [])) λ _ →
  bindTC (formatErrorParts ps) λ str →
  defineFun s (clause [] [] (lit (string str)) ∷ [])

data Two : Set where
  inc : Two
  other : Two

module Inner where
  data Box : Set where
    box : Box

  secret : Nat
  secret = 3
