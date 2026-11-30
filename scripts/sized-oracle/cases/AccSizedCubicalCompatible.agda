{-# OPTIONS --cubical-compatible --sized-types #-}
-- Succeed/Issue1292b in miniature: a family whose only index is a Size gets
-- a transport constructor in the positivity analysis.
module AccSizedCubicalCompatible where
open import Agda.Builtin.Size
data Nat : {size : Size} → Set where
  zero : {size : Size} → Nat {↑ size}
  suc  : {size : Size} → Nat {size} → Nat {↑ size}
sub : {size : Size} → Nat {size} → Nat {∞} → Nat {size}
sub zero    n       = zero
sub (suc m) zero    = suc m
sub (suc m) (suc n) = sub m n
