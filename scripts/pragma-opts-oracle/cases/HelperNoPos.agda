{-# OPTIONS --no-positivity-check #-}
module HelperNoPos where
data D : Set where
  lam : (D → D) → D
