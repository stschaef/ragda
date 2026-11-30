-- A partial module application with a hidden parameter: `N.pick` keeps the
-- second explicit parameter, and must compute through the original's
-- clauses with the first one fixed.
module AccCopyPartial where
open import Prelude0

module M {A : Set} (a b : A) where
  pick : Bool → A
  pick true  = a
  pick false = b

module N = M true

w₁ : T (N.pick false true)
w₁ = unit

w₂ : N.pick true false ≡ true
w₂ = refl
