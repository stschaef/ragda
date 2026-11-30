{-# OPTIONS --injective-type-constructors #-}
module AccInjTyConPostulate where
open import Agda.Builtin.Equality
postulate F : Set → Set
inj : {A B : Set} → F A ≡ F B → A ≡ B
inj refl = refl
