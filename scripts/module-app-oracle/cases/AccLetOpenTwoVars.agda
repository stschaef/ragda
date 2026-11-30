-- `let open M y in …` (Rules/Term.hs:2086): the copies are abstracted over
-- the whole context (x, y), and a use inside the body is re-applied to the
-- `new` variables withAnonymousModule records.  The module argument is the
-- *second* variable, so applying the copy to the wrong one is visible.
module AccLetOpenTwoVars where
open import Prelude0

module M (b : Bool) where
  get : Bool → Bool
  get true  = b
  get false = b

f : Bool → Bool → Bool
f x y = let open M y in get x

w : T (f false true)
w = unit
