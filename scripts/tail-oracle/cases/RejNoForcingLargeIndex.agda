{-# OPTIONS --no-forcing #-}
module RejNoForcingLargeIndex where

-- With forcing, `S` is forced by the index and need not fit in `Set`;
-- with --no-forcing it must ([ConstructorDoesNotFitInData]).
data A : Set₁ → Set where
  C : (S : Set₁) → A S
