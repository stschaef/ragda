-- No flag here: the importer of a module with postulated metas needs none.
module Mid where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib public

mid : two ≡ suc hole
mid = refl
