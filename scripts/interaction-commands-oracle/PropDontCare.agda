{-# OPTIONS --prop #-}
-- checkExpr's irrelevantIfProp (Rules/Term.hs:1514): a term checked
-- against a Prop type comes back as `DontCare`, which prints as `_`
-- (test/interaction/Issue3337).  An inferred one (`p` at the top level) is
-- not checked against its type and prints as itself.
module PropDontCare where

open import Agda.Builtin.Nat

postulate
  P : Prop
  p : P

record Box (X : Prop) : Set where
  constructor box
  field unbox : X
open Box

test : P → Box P
test = λ x → box x

test₂ : P → Box P
test₂ x = box x

data Sq (A : Set) : Prop where
  sq : A → Sq A

test₃ : Nat → Box (Sq Nat)
test₃ n = box (sq (suc n))

g : .(x : P) → Box P
g x = box x
