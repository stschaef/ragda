{-# OPTIONS --prop --lossy-unification #-}
-- The counterpart of AccPropPrunedMeta: the Prop arguments of `seqS` under
-- the lambda have nothing to be mined from (the two arguments are postulated
-- at their own unknown proofs, and `⊤` is a data type, so no eta), and stay
-- unsolved.
module RejPropPrunedMetaUnsolved where

data ⊤ : Prop where
  tt : ⊤

data ⊥ : Prop where

data V : Set where
  l r : V

≤ : V → V → Prop
≤ l v = ⊤
≤ r r = ⊤
≤ r l = ⊥

trans : ∀ {a b c} → ≤ a b → ≤ b c → ≤ a c
trans {l} {l} {l} x y = tt
trans {l} {l} {r} x y = tt
trans {l} {r} {c} x y = tt
trans {r} {r} {c} x y = y

data Ob : V → Set where
  [1] : Ob l

data Tm : ∀ {a b} (p : ≤ a b) → Ob a → Ob b → Set where
  seqS : ∀ {a b c : V} {Γ : Ob a} {Δ : Ob b} {Θ : Ob c} {p : ≤ a b} {q : ≤ b c}
       → Tm p Γ Δ → Tm q Δ Θ → Tm (trans p q) Γ Θ

postulate
  any : ∀ {a b} {p : ≤ a b} {Γ : Ob a} {Δ : Ob b} → Tm p Γ Δ

test : Tm tt [1] [1] → Tm tt [1] [1]
test = λ (V₁ : Tm tt [1] [1]) → seqS {Δ = [1]} any any
