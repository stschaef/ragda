{-# OPTIONS --cubical #-}
module RejHCompSideBase where
open import Agda.Primitive.Cubical

-- checkPrimHComp: the system must meet the base at i0.  Without the check
-- this is a well-typed hcomp whose i1 side (a0) is not its base (a1), and
-- `hcomp {φ = i1}` computes to the side: a "path" from a1 to a0.
postulate
  A : Set
  a0 a1 : A

bad : A
bad = primHComp {φ = i1} (λ _ _ → a0) a1
