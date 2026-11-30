module RejFmtShadowed where
open import FmtBase

-- agda 2.9.0 prints `secret` here although the let-bound `secret` is a
-- local of the metaprogram expression; ragda cannot reproduce which scope
-- is current at evaluation, so it refuses rather than print `Inner.secret`.
open Inner

unquoteDecl s = let secret = 0 in defFmt s (nameErr (quote Inner.secret) ∷ [])
_ : s ≡ "Inner.secret"
_ = refl
