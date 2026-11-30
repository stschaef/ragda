module RejNoUnivOnFunction where
{-# NO_UNIVERSE_CHECK #-}
f : Set₁
f = Set
data V : Set where
  c : Set → V
