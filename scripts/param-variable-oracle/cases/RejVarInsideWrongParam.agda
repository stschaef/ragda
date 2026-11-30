-- ragda-error: UnequalTypes
-- x : A, but P wants a B.  Applying the module parameters in the wrong
-- order (or not re-applying them) would type x at B and accept.
module RejVarInsideWrongParam where

module M (A B : Set) where
  variable
    x : A

  postulate
    P : B → Set
    p : P x
