module PatSynLib where

open import Agda.Builtin.Nat

pattern ss n = suc (suc n)
pattern two = ss zero
