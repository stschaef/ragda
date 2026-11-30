-- Twin of AccPolarityPragma's F₃: outside the module the parameter is the
-- first argument, and its occurrence is `Mixed`; the pragma's `++` belongs
-- to the second.  Dropping the `Mixed` prefix would misalign the two.
module RejPolarityPragmaModParam where

data ⊤ : Set where
  tt : ⊤

module _ (A : Set) where

  postulate
    F₃ : Set → Set

  {-# POLARITY F₃ ++ #-}

data D₃ : Set where
  c : F₃ D₃ ⊤ → D₃
