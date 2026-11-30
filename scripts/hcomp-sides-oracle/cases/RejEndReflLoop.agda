{-# OPTIONS --cubical #-}
-- As AccEndReflLoop, with the wrong parity.
module RejEndReflLoop where
open import HSBase

test : flips (λ j → wm (loop i1) (reflLoop j)) ≡ false
test = refl
