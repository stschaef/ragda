{-# OPTIONS --cubical #-}
-- As AccIxHITTranspSq, with the wrong parity.
module RejIxHITTranspSq where
open import IxHITTransp

test : flips (λ j → toS (transp (λ i → W true) i0 (sq j))) ≡ false
test = refl
