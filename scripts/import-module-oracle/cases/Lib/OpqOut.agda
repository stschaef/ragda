module Lib.OpqOut where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Lib.Opq

-- No `unfolding b`: the imported opaque body stays hidden.
p : b ≡ true
p = refl
