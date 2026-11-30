-- Agda.Builtin.FromNeg and FromString: `-2 : Z` is `fromNeg 2`,
-- `"x" : Tag` is `fromString "x"`.
module AccLibraryFromNegString where
open import Agda.Builtin.Nat
open import Agda.Builtin.String
open import Agda.Builtin.Equality
open import Agda.Builtin.FromNeg
open import Agda.Builtin.FromString

record ⊤ : Set where
  constructor tt

data Z : Set where
  neg : Nat → Z

data Tag : Set where
  tag : String → Tag

instance
  top : ⊤
  top = tt

  NegZ : Negative Z
  NegZ = record { Constraint = λ _ → ⊤ ; fromNeg = λ n → neg n }

  StrTag : IsString Tag
  StrTag = record { Constraint = λ _ → ⊤ ; fromString = λ s → tag s }

  -- the "x" under `tag` is overloaded too
  StrString : IsString String
  StrString = record { Constraint = λ _ → ⊤ ; fromString = λ s → s }

thm : -2 ≡ neg 2
thm = refl

thm′ : "x" ≡ tag "x"
thm′ = refl
