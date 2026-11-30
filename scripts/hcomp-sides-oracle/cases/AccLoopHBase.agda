{-# OPTIONS --cubical #-}
-- wm (loop i) at a constant hcomp: the hcomp clause under the interval variable i keeps the loop (one flip).
module AccLoopHBase where
open import HSBase

test : flips (λ i → wm (loop i) (hbase i)) ≡ true
test = refl
