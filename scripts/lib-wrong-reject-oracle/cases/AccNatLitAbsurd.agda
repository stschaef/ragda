-- stdlib Data.Nat.Properties m<1+n⇒m<n∨m≡n: the missing {suc m} {0} case is
-- absurd, which coverage only sees when the literal 0 is split as `zero`
-- (expandLitPattern, Rules/LHS.hs:1062).
module AccNatLitAbsurd where

open import Agda.Builtin.Nat renaming (Nat to ℕ) hiding (_<_)
open import Agda.Builtin.Equality

infixr 1 _⊎_
data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

infix 4 _≤_ _<_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n}                 → zero  ≤ n
  s≤s : ∀ {m n} (m≤n : m ≤ n) → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

map : ∀ {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
map f g (inj₁ x) = inj₁ (f x)
map f g (inj₂ y) = inj₂ (g y)

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

f : ∀ {m n} → m < suc n → m < n ⊎ m ≡ n
f {0}     {0}     _       = inj₂ refl
f {0}     {suc n} _       = inj₁ (s≤s z≤n)
f {suc m} {suc n} (s≤s p) = map s≤s cong-suc (f p)

-- and it computes
test : f {2} {2} (s≤s (s≤s (s≤s z≤n))) ≡ inj₂ refl
test = refl

pred′ : ℕ → ℕ
pred′ 0       = 0
pred′ (suc n) = n

test₂ : pred′ 3 ≡ 2
test₂ = refl

g : ℕ → ℕ → ℕ
g 0       _       = 10
g (suc m) 0       = 11
g (suc m) (suc n) = 12

test₃ : g 2 0 ≡ 11
test₃ = refl
