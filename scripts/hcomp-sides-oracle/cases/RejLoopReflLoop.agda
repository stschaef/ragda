{-# OPTIONS --cubical #-}
-- As AccLoopReflLoop, with the wrong parity.
module RejLoopReflLoop where
open import HSBase

test : flips (λ i → wm (loop i) (reflLoop i)) ≡ true
test = refl
