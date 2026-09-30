open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

transport : ∀ {ℓ} {A B : Set ℓ} → A ≡ B → A → B
transport p a = primTransp (λ i → p i) i0 a

-- Level-monomorphic spellings.  `f ≡ f` at a function type leaves its level
-- meta unsolved in this build today (a FunSort/level-solving gap that has
-- nothing to do with the Kan operations), so the Pi cases pin it.
_≡0_ : {A : Set} → A → A → Set
x ≡0 y = x ≡ y

tr0 : (A : Set) (φ : I) → A → A
tr0 A φ a = primTransp (λ _ → A) φ a

hc0 : {A : Set} → (I → Partial i0 A) → A → A
hc0 {A} u a = primHComp {lzero} {A} {i0} u a

Path0 : Set
Path0 = _≡_ {A = Nat} 0 0
