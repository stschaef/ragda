module RejQNameLessSwapped where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection

postulate A B : Set

-- A is NameId 2 and B is 4 in this module, so A < B.
_ : primQNameLess (quote B) (quote A) ≡ true
_ = refl
