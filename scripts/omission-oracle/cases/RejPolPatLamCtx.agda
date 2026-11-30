module RejPolPatLamCtx where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
module P (x : A) where
  f : Nat → A
  f = λ { zero → op x x ; (suc _) → a0 }
bad : ∀ {a b} → P.f a 0 ≡ P.f b 0
bad = refl
