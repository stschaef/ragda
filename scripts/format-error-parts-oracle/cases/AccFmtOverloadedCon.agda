module AccFmtOverloadedCon where
open import FmtBase

-- Two constructors named `inc` (1Lab.Truncation's shape): the
-- constructor still prints unqualified (AmbiguousConProjs).
data Three : Set where
  inc : Three

unquoteDecl s1 = defFmt s1 (termErr (con (quote Three.inc) []) ∷ [])
_ : s1 ≡ "inc"
_ = refl

unquoteDecl s2 = defFmt s2 (termErr (con (quote Two.inc) []) ∷ [])
_ : s2 ≡ "inc"
_ = refl

-- A defined name that is not a constructor prints qualified when its
-- short name is ambiguous.
module M where
  other′ : Nat
  other′ = 1
module N where
  other′ : Nat
  other′ = 2
open M
open N

unquoteDecl s3 = defFmt s3 (nameErr (quote M.other′) ∷ [])
_ : s3 ≡ "M.other′"
_ = refl
