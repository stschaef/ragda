-- A reference to a generated with-function quotes as `def`, and its name is
-- `withFunctionName s = freshName_ (s ++ show i)` for the fresh `NameId i`
-- (ConcreteToAbstract.hs:3532), minted before the with-clauses are scope
-- checked (ConcreteToAbstract.hs:3594).  The numbers are agda 2.9.0's.
module AccWithNameQuote where

open import WithNames
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.String

j : Bool → Bool
j b with not b
... | c = c

imported : names ≡
  "WithNames.with-22" ∷ "WithNames.with-50" ∷ "WithNames.P.-rewrite106" ∷
  "WithNames.P.with-120" ∷ "WithNames.R.with-136" ∷ "WithNames.with-152" ∷ []
imported = refl

-- A rewrite's function is named after its right-hand side and where block,
-- and before the with-function under it.
rewrites : names2 ≡
  "WithNames.-rewrite208" ∷ "WithNames.-rewrite232" ∷ "WithNames.with-236" ∷
  "WithNames.-invert264" ∷ []
rewrites = refl

here : (wname j ∷ wname f ∷ []) ≡ "AccWithNameQuote.with-6" ∷ "WithNames.with-22" ∷ []
here = refl
