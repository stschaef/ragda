module Lib where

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

-- Printed while this module is checked: in the scope of the declaration,
-- whichever role the module is checked in (formatErrorParts' prettyTCM is
-- getScope's).  An unquoteDecl, an unquoteDef, and a macro in a term.
unquoteDecl s1 = defFmt s1 (strErr "a" ∷ nameErr (quote Two) ∷ strErr "b\nc" ∷ [])

unquoteDecl s2 = defFmt s2 (termErr (con (quote other) []) ∷ strErr " " ∷ nameErr (quote Inner.secret) ∷ [])

s3 : String
unquoteDef s3 = bindTC (formatErrorParts (nameErr (quote s2) ∷ [])) λ str →
  defineFun s3 (clause [] [] (lit (string str)) ∷ [])

macro
  fmt : List ErrorPart → Term → TC ⊤
  fmt ps hole = bindTC (formatErrorParts ps) λ str → unify hole (lit (string str))

s4 : String
s4 = fmt (nameErr (quote Inner.Box) ∷ strErr "/" ∷ termErr (def (quote _+_) []) ∷ [])
