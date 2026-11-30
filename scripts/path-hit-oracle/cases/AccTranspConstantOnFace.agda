{-# OPTIONS --cubical #-}
module AccTranspConstantOnFace where
open import Agda.Primitive.Cubical

-- The accepting sibling of RejTranspNotConstant: a constant line passes
-- checkPrimTrans at φ = i1, and at φ = i0 any line does.
postulate
  A : Set
  a : A
  L : I → Set
  b : L i0

ok : A
ok = primTransp (λ _ → A) i1 a

ok2 : L i1
ok2 = primTransp (λ i → L i) i0 b
