module RejInferInstanceParam where

open import PostInferInst

-- The instance is the module parameter's, not the function argument's.
check : C.k (P.i (f 3 7)) ≡ 7
check = refl
