-- Twin of AccLetOpenTwoVars: `f true false` is the module argument `false`.
module RejLetOpenTwoVars where
open import Prelude0

module M (b : Bool) where
  get : Bool → Bool
  get true  = b
  get false = b

f : Bool → Bool → Bool
f x y = let open M y in get x

w : T (f true false)
w = unit
