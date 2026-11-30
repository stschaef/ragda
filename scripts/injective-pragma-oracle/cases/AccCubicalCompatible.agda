{-# OPTIONS --cubical-compatible #-}
module AccCubicalCompatible where
-- TypeConInjectivity is `illegal` for the left inverse (LeftInverse.hs:67);
-- under --cubical-compatible agda still accepts the clause (the row's name is
-- what agda 2.9.0 does; the oracle checks it).
open import Agda.Builtin.Equality

data D (A : Set) : Set where

{-# INJECTIVE D #-}

test : {A₁ A₂ : Set} → D A₁ ≡ D A₂ → A₁ ≡ A₂
test refl = refl
