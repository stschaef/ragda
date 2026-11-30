-- RejLitEqualNotConflict's sibling: with the `sa'` clause it is accepted.
module AccLitEqualBoth where

open import Agda.Builtin.String

data Bool : Set where
  true false : Bool

data S : String -> Set where
  sa  : (s : String) -> S s
  sa' : S "a"

f : S "a" -> Bool
f (sa .("a")) = true
f sa'         = false
