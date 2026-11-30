{-# OPTIONS --cubical #-}
module RejTranspNotConstant where
open import Agda.Primitive.Cubical

-- checkPrimTrans: on φ the family must be constant.  With φ = i1 transp is
-- the identity, so without the check this coerces L i0 to L i1 for any line.
postulate
  L : I → Set
  a : L i0

bad : L i1
bad = primTransp (λ i → L i) i1 a
