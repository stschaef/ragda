{-# OPTIONS --cubical --prop #-}
-- CannotCreateMissingClause's shape on an indexed HIT matched at a concrete
-- index (no index equivalence, so no transpX clauses): the hcomp clause
-- cannot compose in the target, a Prop.
module RejIxHITHCompProp where
open import IxHITBase

data W : Bool → Set where
  a  : W true
  sq : a ≡ a

g : (Q : Prop) → W true → Q → Q
g Q a q = q
g Q (sq i) q = q
