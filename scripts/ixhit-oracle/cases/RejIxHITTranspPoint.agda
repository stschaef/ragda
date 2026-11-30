{-# OPTIONS --cubical #-}
-- As AccIxHITTranspPoint, with the field not transported.
module RejIxHITTranspPoint where
open import IxHITTransp

test : field' (transp (λ i → V (ua notEquiv i) true) i0 (pt false)) ≡ false
test = refl
