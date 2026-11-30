{-# OPTIONS --injective-type-constructors #-}
module AccInjTyConData where
open import Agda.Builtin.Equality
data D (A : Set) : Set where
record R (A : Set) : Set where
inj : {A B : Set} → D A ≡ D B → A ≡ B
inj refl = refl
injR : {A B : Set} → R A ≡ R B → A ≡ B
injR refl = refl
