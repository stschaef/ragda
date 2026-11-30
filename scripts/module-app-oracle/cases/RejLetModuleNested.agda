-- Twin of AccLetModuleNested: `P.f true true true` is `not true`.
module RejLetModuleNested where
open import Prelude0

module M (c : Bool) where
  get : Bool → Bool
  get true  = c
  get false = not c

module P (b : Bool) where
  f : Bool → Bool → Bool
  f x = λ y → let module N = M (not x) in N.get y

w : T (P.f true true true)
w = unit
