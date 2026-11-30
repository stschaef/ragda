{-# OPTIONS --cubical --lossy-unification #-}
module AccPathBlocked where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma

data S¹ : Set where
  base : S¹
  loop : base ≡ base

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} _ = x

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym p i = p (~ i)

_∙_ : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i = primHComp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)

cong : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} (f : (a : A) → B a) {x y : A}
       (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)

cong₂ : ∀ {ℓ ℓ' ℓ''} {A : Set ℓ} {B : A → Set ℓ'} {C : (a : A) → (b : B a) → Set ℓ''}
        (f : (a : A) → (b : B a) → C a b) {x y : A} (p : x ≡ y)
        {u : B x} {v : B y} (q : PathP (λ i → B (p i)) u v)
        → PathP (λ i → C (p i) (q i)) (f x u) (f y v)
cong₂ f p q i = f (p i) (q i)

data Tr (n : Nat) (A : Set) : Set where
  ∣_∣ : A → Tr n A

hLevelTrunc : Nat → Set → Set
hLevelTrunc zero A = ⊤
hLevelTrunc (suc n) A = Tr n A

∣_∣ₕ : ∀ {A : Set} {n : Nat} → A → hLevelTrunc n A
∣_∣ₕ {n = zero} x = tt
∣_∣ₕ {n = suc n} x = ∣ x ∣

Sn : Nat → Set
Sn zero = ⊤
Sn (suc n) = S¹

ptSn : (n : Nat) → Sn n
ptSn zero = tt
ptSn (suc n) = base

K : Nat → Set
K zero = Nat
K (suc n) = hLevelTrunc (3 + n) (Sn (suc n))

Pointed : Set₁
Pointed = Σ Set (λ A → A)

typ : Pointed → Set
typ = fst

K-ptd : (n : Nat) → Pointed
K-ptd zero = K zero , 0
K-ptd (suc n) = K (suc n) , ∣ ptSn (suc n) ∣

Ω : Pointed → Pointed
Ω (A , a) = (a ≡ a) , refl

_+ₖ_ : {n : Nat} → K n → K n → K n
_+ₖ_ {n = zero} x y = x + y
_+ₖ_ {n = suc n} ∣ x ∣ ∣ y ∣ = ∣ y ∣

-ₖ_ : {n : Nat} → K n → K n
-ₖ_ {n = zero} x = x
-ₖ_ {n = suc n} ∣ x ∣ = ∣ x ∣

postulate
  ∙≡+₁ : (p q : typ (Ω (K-ptd 1))) → p ∙ q ≡ cong₂ _+ₖ_ p q
  rCancel : ∀ {ℓ} {A : Set ℓ} {x : A} (p : x ≡ x) → p ∙ p ≡ refl

help : (λ i → ∣ loop i ∣ₕ +ₖ (-ₖ ∣ loop i ∣ₕ)) ≡ refl
help = sym (∙≡+₁ (cong ∣_∣ₕ loop) (cong ∣_∣ₕ loop)) ∙ rCancel _
