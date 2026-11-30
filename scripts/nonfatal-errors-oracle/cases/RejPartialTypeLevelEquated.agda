module RejPartialTypeLevelEquated where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
-- Two different partial functions, both stuck at their missing case: the
-- conversion check must not equate the two stuck applications.
data ⊥ : Set where
data Unit : Set where
  tt : Unit
F : Bool → Set
F true = Unit
G : Bool → Set
G true = ⊥
cast : F false → G false
cast x = x
p : F false ≡ G false
p = refl
