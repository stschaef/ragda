{-# OPTIONS --prop #-}
-- Prop-typed arguments wrapped in DontCare still match an absurd pattern,
-- compare equal, and reduce under their constructor.
module AccPropAbsurdEq where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Prop where

elim : ⊥ → Nat
elim ()

postulate P : Prop

record Box (X : Prop) : Set where
  constructor box
  field unbox : X
open Box

t₁ : (x y : P) → box x ≡ box y
t₁ x y = refl

data Sq (A : Set) : Prop where
  sq : A → Sq A

get : Box (Sq Nat) → Nat → Nat
get (box _) k = k

t₂ : (n : Nat) → get (box (sq n)) 3 ≡ 3
t₂ n = refl
