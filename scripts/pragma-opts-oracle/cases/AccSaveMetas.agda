{-# OPTIONS --save-metas #-}
module AccSaveMetas where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
id : {A : Set} → A → A
id x = x
ok : id 3 ≡ 3
ok = refl
