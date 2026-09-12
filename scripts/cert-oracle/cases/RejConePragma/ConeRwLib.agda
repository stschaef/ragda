{-# OPTIONS --rewriting #-}
module ConeRwLib where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# BUILTIN EQUALITY _≡_ #-}

postulate
  A             : Set
  notAnEquation : A

-- Rejected by `agda`.  The importing module must inherit that: a dropped
-- pragma inside an *import* reaches neither the signature nor any list of
-- what was ignored, which is what the `D::Import` arm of `certifiable_decl`
-- is written about.
{-# REWRITE notAnEquation #-}
