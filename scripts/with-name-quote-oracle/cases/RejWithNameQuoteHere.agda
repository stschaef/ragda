-- AccWithNameQuote's local with-function, numbered after its clause's `b`
-- and `c`.
module RejWithNameQuoteHere where

open import WithNames
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.String

j : Bool → Bool
j b with not b
... | c = c

here : (wname j ∷ []) ≡ "RejWithNameQuoteHere.with-10" ∷ []
here = refl
