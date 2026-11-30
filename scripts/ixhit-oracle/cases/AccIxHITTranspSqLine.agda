{-# OPTIONS --cubical #-}
-- As AccIxHITTranspSq along an index line that is an hcomp.
module AccIxHITTranspSqLine where
open import IxHITTransp

test : flips (λ j → toS (transp (λ i → W (tt' i)) i0 (sq j))) ≡ true
test = refl
