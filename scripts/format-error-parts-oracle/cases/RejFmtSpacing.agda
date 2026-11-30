module RejFmtSpacing where
open import FmtBase

-- hcat: no space is inserted between parts.
unquoteDecl s = defFmt s (nameErr (quote Two) ∷ nameErr (quote Nat) ∷ [])
_ : s ≡ "Two Nat"
_ = refl
