-- Under --no-infer-absurd-clauses a split keeps the clause whose telescope
-- is empty (MakeCase.hs:472, test/interaction/Issue6434).
-- Must-fail: dropping it whatever the option says answers one clause.
{-# OPTIONS --no-infer-absurd-clauses #-}
module MakeCaseNoInferAbsurd where

data Bool : Set where
  false true : Bool

data _≡_ (x : Bool) : Bool → Set where
  refl : x ≡ x

f : ∀ b → b ≡ true → Bool
f b eq = {!!}
