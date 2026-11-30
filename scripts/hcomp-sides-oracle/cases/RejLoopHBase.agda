{-# OPTIONS --cubical #-}
-- As AccLoopHBase, with the wrong parity.
module RejLoopHBase where
open import HSBase

test : flips (λ i → wm (loop i) (hbase i)) ≡ false
test = refl
