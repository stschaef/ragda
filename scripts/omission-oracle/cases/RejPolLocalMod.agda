module RejPolLocalMod where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
module M (y : A) where
  k : A
  k = op y y
f : A → A
f x = M.k x
bad : ∀ {a b} → f a ≡ f b
bad = refl
