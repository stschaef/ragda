{-# OPTIONS --cubical --guarded #-}
-- ccl's library-wide flags minus the out-of-scope --rewriting: the flag on a
-- file that uses no guarded construct (census repro Guarded0).
module AccGuardedPlain where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data ⊤ : Set where
  tt : ⊤

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} = λ _ → x

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (primINeg i)

_ : sym (refl {x = tt}) ≡ refl
_ = refl
