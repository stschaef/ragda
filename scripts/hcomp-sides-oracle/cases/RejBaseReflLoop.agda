{-# OPTIONS --cubical #-}
-- As AccBaseReflLoop, with the wrong parity.
module RejBaseReflLoop where
open import HSBase

test : flips (λ j → wm (loop i0) (reflLoop j)) ≡ false
test = refl
