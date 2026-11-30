-- literalStrategy's LitConflict (Unify.hs:391): two distinct literals cannot
-- be equal, so `sb` cannot build `S "a"` and one clause covers.
module AccLitConflictString where

open import Agda.Builtin.String

data Bool : Set where
  true false : Bool

data S : String -> Set where
  sa : S "a"
  sb : S "b"

f : S "a" -> Bool
f sa = true
