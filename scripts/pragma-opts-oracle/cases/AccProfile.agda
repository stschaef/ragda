{-# OPTIONS --profile=interactive --profile=metas #-}
module AccProfile where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
ok : 2 + 2 ≡ 4
ok = refl
