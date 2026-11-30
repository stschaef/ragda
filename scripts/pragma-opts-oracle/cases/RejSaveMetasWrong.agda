{-# OPTIONS --save-metas #-}
module RejSaveMetasWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
id : {A : Set} → A → A
id x = x
ok : id 3 ≡ 4
ok = refl
