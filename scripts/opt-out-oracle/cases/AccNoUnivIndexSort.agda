{-# OPTIONS --without-K #-}
module AccNoUnivIndexSort where
{-# NO_UNIVERSE_CHECK #-}
data D : Set₁ → Set where
  c : D Set
