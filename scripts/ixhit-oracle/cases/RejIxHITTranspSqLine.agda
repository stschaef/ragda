{-# OPTIONS --cubical #-}
-- As AccIxHITTranspSqLine, with the wrong parity.
module RejIxHITTranspSqLine where
open import IxHITTransp

test : flips (λ j → toS (transp (λ i → W (tt' i)) i0 (sq j))) ≡ false
test = refl
