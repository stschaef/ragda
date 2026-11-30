module AccCopattern where

open import ShowDef
open import Agda.Builtin.Bool

record R : Set where
  field a b : Nat
open R
f : R
a f = 1
b f = 2

_ : defOf f ≡ "function (clause [] | vrw:(proj AccCopattern.R.a) ∷ [] = (lit nat 1)) ∷ (clause [] | vrw:(proj AccCopattern.R.b) ∷ [] = (lit nat 2)) ∷ []"
_ = refl
