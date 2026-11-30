-- The copy is made two modules deep (context `B b`) and used one module out
-- (only `B` applied), so `apply cl args` instantiates a proper prefix of the
-- clause telescope and keeps the rest (Substitute.hs Apply Clause's newTel).
module AccCopyDataNested where
open import Prelude0

module M (A : Set) (a : A) where
  data D : A → Set where
    here : D a

module P (B : Set) where
  module Q (b : B) where
    open M B b public
  get : (b : B) → Q.D b b
  get b = Q.here

module R = P Bool

w : R.Q.D true true
w = R.get true

v : T (not false)
v = unit
