-- Twin of AccCopyPartial: the copy must not reduce differently from the
-- original; `N.pick false x` is `x`, here `false`.
module RejCopyPartial where
open import Prelude0

module M {A : Set} (a b : A) where
  pick : Bool → A
  pick true  = a
  pick false = b

module N = M true

w : T (N.pick false false)
w = unit
