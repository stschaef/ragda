module AccFmtNames where
open import FmtBase

-- Strings, names, and bare-name terms, with newlines.
unquoteDecl s1 = defFmt s1 (strErr "a" ∷ nameErr (quote Two) ∷ strErr "b\nc" ∷ [])
_ : s1 ≡ "aTwob\nc"
_ = refl

unquoteDecl s2 = defFmt s2 (termErr (def (quote _+_) []) ∷ [])
_ : s2 ≡ "_+_"
_ = refl

-- A constructor, and a name only in scope qualified.
unquoteDecl s3 = defFmt s3 (termErr (con (quote other) []) ∷ strErr " " ∷ nameErr (quote Inner.secret) ∷ [])
_ : s3 ≡ "other Inner.secret"
_ = refl

-- A trailing newline is an empty last line.
unquoteDecl s4 = defFmt s4 (strErr "x\n" ∷ [])
_ : s4 ≡ "x\n"
_ = refl

unquoteDecl s5 = defFmt s5 []
_ : s5 ≡ ""
_ = refl

-- unquoteDef too.
s6 : String
unquoteDef s6 = bindTC (formatErrorParts (nameErr (quote s5) ∷ [])) λ str →
  defineFun s6 (clause [] [] (lit (string str)) ∷ [])
_ : s6 ≡ "s5"
_ = refl
