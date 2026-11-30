-- Twin of AccPolarityPragma's F₄: the occurrence is in an argument the
-- pragma does not list, which is `Mixed`.
module RejPolarityPragmaUnlisted where

postulate
  F₄ : ∀ {a} → Set a → Set a → Set a

{-# POLARITY F₄ * ++ #-}

data D₄ (A : Set) : Set where
  c : F₄ A (D₄ A) → D₄ A
