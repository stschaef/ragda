{-# OPTIONS --no-copatterns #-}
module RejNoCopatternsWith where
open import Agda.Builtin.Bool
record R : Set where
  field fld : Bool
open R
r : Bool → R
fld (r b) with b
... | x = x
