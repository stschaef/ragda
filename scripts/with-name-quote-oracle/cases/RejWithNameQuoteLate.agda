-- AccWithNameQuote with the numbers a with-function gets when it is named
-- after its clauses are scope checked (each clause's bound names first).
module RejWithNameQuoteLate where

open import WithNames
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.String

imported : names ≡
  "WithNames.with-26" ∷ "WithNames.with-74" ∷ "WithNames.P.-rewrite106" ∷
  "WithNames.P.with-124" ∷ "WithNames.R.with-138" ∷ "WithNames.with-156" ∷ []
imported = refl
