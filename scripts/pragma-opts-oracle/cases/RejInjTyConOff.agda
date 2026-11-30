-- no flag
module RejInjTyConOff where
open import Agda.Builtin.Equality
postulate F : Set → Set
inj : {A B : Set} → F A ≡ F B → A ≡ B
inj refl = refl
