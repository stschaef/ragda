-- stdlib Data.Nat.Properties ⊔≡⊔′: `with e in eq` (the inspect idiom,
-- Rules/Def.hs withRHS IdiomType; piAbstract IdiomType, Abstract.hs:80).
-- `eq : e ≡ p` in the branch for pattern p, in that direction.
module RejWithInValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

isZero : Nat → Bool
isZero zero    = true
isZero (suc _) = false

data Insp (n : Nat) : Set where
  yes : isZero n ≡ true  → Insp n
  no  : isZero n ≡ false → Insp n

h : (n : Nat) → Insp n
h n with isZero n in eq
... | true  = yes eq
... | false = no eq

isYes : ∀ {n} → Insp n → Bool
isYes (yes _) = true
isYes (no _)  = false

test₀ : h 0 ≡ yes refl
test₀ = refl

test₁ : isYes (h 3) ≡ true
test₁ = refl

-- using the equation, as stdlib does with `subst T eq`
data ⊥ : Set where
record ⊤ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

data K (m n : Nat) : Set where
  lt : T (m < n) → K m n
  ge : (m < n) ≡ false → K m n

k : (m n : Nat) → K m n
k m n with m < n in eq
... | true  = lt (subst T (sym eq) _)
... | false = ge eq

-- two with-expressions, only the second named
two : (n : Nat) → Bool
two n with isZero n | n < 3 in lt₃
... | true  | _     = true
... | false | true  = isZero n
... | false | false = false

test₂ : two 5 ≡ false
test₂ = refl
