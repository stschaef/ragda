{-# OPTIONS --cubical #-}
-- As AccIxHITTranspFieldLoop, with the wrong parity.
module RejIxHITTranspFieldLoop where
open import IxHITTransp

test : flips (λ j → vS (transp (λ i → V (ua notEquiv i) (tt' i)) i0 (lp false j))) ≡ false
test = refl
