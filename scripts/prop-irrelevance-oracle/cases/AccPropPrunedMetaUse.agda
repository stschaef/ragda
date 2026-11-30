{-# OPTIONS --prop --lossy-unification #-}
-- synEq goes under two DontCares (SyntacticEquality.hs:172) and instantiates
-- the heads beneath, so compareIrrelevant (Conversion.hs:1248-1264) sees the
-- pruned meta `_p Γ` rather than the instantiated `_p Γ V₁` and mines it from
-- `Tm tt [1] [1]`.  (ccl Gluing.CBPV.Pure.Additive: seqS under a lambda.)
module AccPropPrunedMetaUse where

record ⊤ : Prop where
  constructor tt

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
  [F] : Ob l → Ob r

variable
  k₁ k₂ k₃ : V
  Γ Δ Θ : Ob k₁
  p q : ≤ k₁ k₂

data Tm : (p : ≤ k₁ k₂) → Ob k₁ → Ob k₂ → Set where
  seqS : Tm p Γ Δ → Tm q Δ Θ → Tm (trans p q) Γ Θ
  one : Tm tt [1] [1]

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field fst : A
        snd : B fst

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

rec : {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
rec f g (inl x) = f x
rec f g (inr x) = g x

fiber : {A B : Set} (f : A → B) (y : B) → Set
fiber {A = A} f y = Σ A λ x → f x ≡ y

Can : Tm tt [1] [1] → Set
Can W = fiber (λ (V₁ : Tm tt [1] [1]) → seqS V₁ one) W
      ⊎ fiber (λ (V₂ : Tm tt [1] [1]) → seqS V₂ one) W

use : ∀ W → Can W → Tm tt [1] [1]
use W c = rec (λ (V₁ , e) → V₁) (λ (V₂ , e) → V₂) c
