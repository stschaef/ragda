-- Succeed/Polarity-pragma's shapes: a POLARITY pragma sets the postulate's
-- defArgOccurrences / defPolarity (Rules/Decl.hs:661-724), with module
-- parameters `Mixed` in front (abstract tel, Substitute.hs:676).
module AccPolarityPragma where

data ⊥ : Set where

postulate
  ∥_∥ : Set → Set

{-# POLARITY ∥_∥ ++ #-}

data D : Set where
  c : ∥ D ∥ → D

postulate
  F₁ : Set → Set → Set₁ → Set₁ → Set₁ → Set

{-# POLARITY F₁ _ ++ + - * #-}

data D₁ : Set where
  c : F₁ (D₁ → ⊥) D₁ Set Set Set → D₁

module _ (A : Set₁) where

  postulate
    F₃ : Set → Set

  {-# POLARITY F₃ ++ #-}

data D₃ : Set where
  c : F₃ Set D₃ → D₃

postulate
  F₄ : ∀ {a} → Set a → Set a → Set a

{-# POLARITY F₄ * ++ #-}

data D₄ (A : Set) : Set where
  c : F₄ (D₄ A) A → D₄ A
