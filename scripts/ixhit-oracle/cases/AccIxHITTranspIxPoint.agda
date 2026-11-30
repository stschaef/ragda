{-# OPTIONS --cubical #-}
-- The index goes round the loop: the point constructor comes back under transpX at the loop, which the function reads as one flip.
module AccIxHITTranspIxPoint where
open import IxHITTransp

test : gU (transp (λ i → U (loop i)) i0 u) ≡ true
test = refl
