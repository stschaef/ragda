module RejFmtQualified where
open import FmtBase

-- `secret` is only in scope as `Inner.secret`.
unquoteDecl s = defFmt s (nameErr (quote Inner.secret) ∷ [])
_ : s ≡ "secret"
_ = refl
