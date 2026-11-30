{-# OPTIONS --cubical #-}
module AccExtLamCopatternSelf where
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path

private
  variable
    ℓ ℓ' : Level
    A A' : Set ℓ
    B : A → Set ℓ

_∘_ : ∀ {a b c} {X : Set a} {Y : X → Set b} {Z : (x : X) → Y x → Set c}
      (g : {x : X} (y : Y x) → Z x y) (f : (x : X) → Y x) (x : X) → Z x (f x)
g ∘ f = λ x → g (f x)

cong : ∀ {a b} {X : Set a} {Y : X → Set b} (f : (x : X) → Y x) {x y : X} (p : x ≡ y) →
       PathP (λ i → Y (p i)) (f x) (f y)
cong f p i = f (p i)

isOfHLevelDep : Nat → {A : Set ℓ} (B : A → Set ℓ') → Set (ℓ ⊔ ℓ')
isOfHLevelDep 0 {A = A} B = {a : A} → Σ (B a) (λ b → {a' : A} (b' : B a') (p : a ≡ a') → PathP (λ i → B (p i)) b b')
isOfHLevelDep 1 {A = A} B = {a0 a1 : A} (b0 : B a0) (b1 : B a1) (p : a0 ≡ a1) → PathP (λ i → B (p i)) b0 b1
isOfHLevelDep (suc (suc n)) {A = A} B = {a0 a1 : A} (b0 : B a0) (b1 : B a1) → isOfHLevelDep (suc n) {A = a0 ≡ a1} (λ p → PathP (λ i → B (p i)) b0 b1)

isContrDep : {A : Set ℓ} (B : A → Set ℓ') → Set (ℓ ⊔ ℓ')
isContrDep = isOfHLevelDep 0

-- a copattern lambda at a dependent record: the .snd clause's type mentions
-- self .fst, which reduces through the .fst clause only if self is the lambda
-- applied to its context (inFreshModuleIfFreeParams; Cubical.Foundations.HLevels)
isContrDep∘
  : {A' : Set ℓ} (f : A' → A) → isContrDep B → isContrDep (B ∘ f)
isContrDep∘ f cB {a} = λ where
  .fst → cB .fst
  .snd b' p → cB .snd b' (cong f p)
