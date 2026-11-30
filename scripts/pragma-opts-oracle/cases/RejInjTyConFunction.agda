{-# OPTIONS --injective-type-constructors #-}
module RejInjTyConFunction where
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
data ⊥ : Set where
G : Bool → Set
G true = ⊥
G false = ⊥
-- G is a function: not injective, even with the flag.
inj : {x y : Bool} → G x ≡ G y → x ≡ y
inj refl = refl
