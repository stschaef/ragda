-- RejWithoutKStringLit without the flag: the Deletion is allowed.
module AccWithKStringLit where

open import Agda.Builtin.String

data P : String -> Set where
  p : P "a"

g : P "a" -> Set₁
g p = Set
