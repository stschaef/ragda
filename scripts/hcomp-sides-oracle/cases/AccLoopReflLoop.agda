{-# OPTIONS --cubical #-}
-- wm (loop i) at refl ∙ loop: winding number two, no flip.
module AccLoopReflLoop where
open import HSBase

test : flips (λ i → wm (loop i) (reflLoop i)) ≡ false
test = refl
