module RejTacticPiSortDom where

open import Agda.Primitive
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality

postulate
  tac : Name → Term → TC ⊤

-- The domain `{@(tactic tac nm) A : Set ℓ}` mentions `nm` only through its
-- tactic, so the sort of the type is computed by strengthening `nm` away
-- (piSort', Substitute.hs:1911).  Upstream never forces the tactic of a
-- PiSort's domain (1lab 1Lab.Reflection.Copattern; ragda panicked).
f : ∀ {ℓ} (nm : Name) → {@(tactic tac nm) A : Set ℓ} → A → Set
f _ _ = ⊤

_ : f (quote f) {A = ⊤} tt ≡ (⊤ → ⊤)
_ = refl
