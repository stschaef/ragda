module InstanceBinderPlain where

-- The twin: instance binders instance search can use raise nothing.
postulate
  A : Set
  P : A → Set
  f : ⦃ x : A ⦄ → A
  g : {B : Set} ⦃ x : B ⦄ → B
  h : (a : A) ⦃ p : P a ⦄ → A
  k : ⦃ x : {a : A} → P a ⦄ → A
