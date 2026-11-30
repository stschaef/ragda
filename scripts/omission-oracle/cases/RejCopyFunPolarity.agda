module RejCopyFunPolarity where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module M (A : Set) (op : A → A → A) where
  twice : A → A
  twice x = op x x
module N = M Nat _+_
t : ∀ {a b} → N.twice a ≡ N.twice b
t = refl
