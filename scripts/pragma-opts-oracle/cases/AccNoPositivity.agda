{-# OPTIONS --no-positivity-check #-}
module AccNoPositivity where
data D : Set where
  lam : (D → D) → D
