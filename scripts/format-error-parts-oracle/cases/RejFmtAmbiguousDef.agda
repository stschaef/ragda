module RejFmtAmbiguousDef where
open import FmtBase

-- An ambiguous non-constructor name is not printed unqualified.
module M where
  other′ : Nat
  other′ = 1
module N where
  other′ : Nat
  other′ = 2
open M
open N

unquoteDecl s = defFmt s (nameErr (quote M.other′) ∷ [])
_ : s ≡ "other′"
_ = refl
