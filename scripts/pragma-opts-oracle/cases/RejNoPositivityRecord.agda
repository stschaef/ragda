{-# OPTIONS --no-positivity-check #-}
module RejNoPositivityRecord where
record U : Set where
  no-eta-equality
  field ap : U → U
