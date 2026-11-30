{-# OPTIONS --cubical #-}
-- transp at an indexed HIT of a path constructor (defineConClause with mtrX and a boundary): the loop survives, one flip.
module AccIxHITTranspSq where
open import IxHITTransp

test : flips (λ j → toS (transp (λ i → W true) i0 (sq j))) ≡ true
test = refl
