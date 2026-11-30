-- AccLitConflictString's must-fail twin: two EQUAL literals are a Deletion,
-- not a LitConflict, so `sa'` builds `S "a"` and its clause is missing.  The
-- one clause goes through `sa`, whose index is a variable, so only coverage
-- ever meets `"a" =?= "a"`.
module RejLitEqualNotConflict where

open import Agda.Builtin.String

data Bool : Set where
  true false : Bool

data S : String -> Set where
  sa  : (s : String) -> S s
  sa' : S "a"

f : S "a" -> Bool
f (sa .("a")) = true
