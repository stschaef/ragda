{-# OPTIONS --cubical #-}
-- As AccIxHITTranspIxPoint, with the index line ignored.
module RejIxHITTranspIxPoint where
open import IxHITTransp

test : gU (transp (λ i → U (loop i)) i0 u) ≡ false
test = refl
