{-# OPTIONS --cubical #-}
-- The i0 face of the clause: wm (loop i0) (hcomp ...) is the hcomp itself, one flip round reflLoop.
module AccBaseReflLoop where
open import HSBase

test : flips (λ j → wm (loop i0) (reflLoop j)) ≡ true
test = refl
