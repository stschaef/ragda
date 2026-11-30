module InstanceBinderNoOutput where

-- InstanceNoOutputTypeName / InstanceArgWithExplicitArg (Rules/Term.hs:405):
-- the instance binders of the binding, under the IsType_ frame of the type
-- they are in.
postulate
  A : Set
  f : ⦃ X : Set ⦄ → Set
  g : {B : Set} ⦃ x y : Set ⦄ (z : B) → Set
  h : A → ⦃ _ : Set ⦄ → A
  k : ⦃ x : A → A ⦄ → A

l : ⦃ X : Set ⦄ {X = Y : Set} → Set
l ⦃ X ⦄ = X
