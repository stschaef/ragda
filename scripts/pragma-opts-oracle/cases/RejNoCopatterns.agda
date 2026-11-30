{-# OPTIONS --no-copatterns #-}
module RejNoCopatterns where
record R : Set₁ where
  field fld : Set
open R
data ⊤ : Set where tt : ⊤
r : R
fld r = ⊤
