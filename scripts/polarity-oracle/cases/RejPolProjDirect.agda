-- Projection applications compared directly, and through a wrapper whose
-- only use of its arguments is under the projection.
module RejPolProjDirect where

open import Agda.Builtin.Equality

record R : Set₁ where
  field
    C : Set
    op : C → C → C
    F  : Set → Set

open R

wrap : (r : R) → C r → C r → C r
wrap r x y = op r x y

wrapF : (r : R) → Set → Set
wrapF r A = F r A

postulate
  r : R
  a b : C r

bad : wrap r a a ≡ wrap r b b
bad = refl
