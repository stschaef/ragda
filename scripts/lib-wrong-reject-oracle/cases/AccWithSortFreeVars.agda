-- `normalise` of a with-expression's type normalises its sort too, starting
-- with instantiating its metas.  ragda only whnf-ed the sort, so `Set (_l Γ)`
-- kept a solved meta applied to all of Γ; splitTelForWith's freeVars then put
-- every pattern variable into Δ₁ and nothing in their types was
-- with-abstracted (stdlib Data.List.Relation.Unary.All.Properties filter⁻,
-- SplitError.UnificationStuck, a 56-module root).
module AccWithSortFreeVars where

open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.List

data ⊥ : Set where

¬_ : ∀ {a} → Set a → Set a
¬ A = A → ⊥

not : Bool → Bool
not true  = false
not false = true

data Reflects {a} (A : Set a) : Bool → Set a where
  ofʸ : ( a :   A) → Reflects A true
  ofⁿ : (¬a : ¬ A) → Reflects A false

record Dec {a} (A : Set a) : Set a where
  constructor _because_
  field
    does  : Bool
    proof : Reflects A does
open Dec

pattern yes a =  true because ofʸ  a
pattern no ¬a = false because ofⁿ ¬a

¬-reflects : ∀ {a} {A : Set a} {b} → Reflects A b → Reflects (¬ A) (not b)
¬-reflects (ofʸ  a) = ofⁿ (λ ¬a → ¬a a)
¬-reflects (ofⁿ ¬a) = ofʸ ¬a

¬? : ∀ {a} {A : Set a} → Dec A → Dec (¬ A)
does  (¬? a?) = not (does a?)
proof (¬? a?) = ¬-reflects (proof a?)

contradiction : ∀ {a w} {A : Set a} {W : Set w} → A → ¬ A → W
contradiction a ¬a with ¬a a
... | ()

_∘_ : ∀ {a b c} {A : Set a} {B : A → Set b} {C : {x : A} → B x → Set c} → (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → ((x : A) → C (g x))
(f ∘ g) x = f (g x)

Pred : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Pred A ℓ = A → Set ℓ

Decidable : ∀ {a ℓ} {A : Set a} → Pred A ℓ → Set (a ⊔ ℓ)
Decidable P = ∀ x → Dec (P x)

filter : ∀ {a p} {A : Set a} {P : Pred A p} → Decidable P → List A → List A
filter P? [] = []
filter P? (x ∷ xs) with does (P? x)
... | false = filter P? xs
... | true  = x ∷ filter P? xs

data All {a p} {A : Set a} (P : Pred A p) : Pred (List A) (a ⊔ p) where
  []  : All P []
  _∷_ : ∀ {x xs} (px : P x) (pxs : All P xs) → All P (x ∷ xs)

private
  variable
    a p q : Level
    A : Set a
    P Q : Pred A p
    xs : List A

module _ (P? : Decidable P) where

  filter⁻ : All Q (filter P? xs) → All Q (filter (¬? ∘ P?) xs) → All Q xs
  filter⁻ {xs = []}          []          []                         = []
  filter⁻ {xs = x ∷ _}       all⁺        all⁻ with P? x  | ¬? (P? x)
  filter⁻ {xs = x ∷ _}       all⁺        all⁻  | yes  Px | yes  ¬Px = contradiction Px ¬Px
  filter⁻ {xs = x ∷ _} (qx ∷ all⁺)       all⁻  | yes  Px | no  ¬¬Px = qx ∷ filter⁻ all⁺ all⁻
  filter⁻ {xs = x ∷ _}       all⁺  (qx ∷ all⁻) | no    _ | yes  ¬Px = qx ∷ filter⁻ all⁺ all⁻
  filter⁻ {xs = x ∷ _}       all⁺        all⁻  | no  ¬Px | no  ¬¬Px = contradiction ¬Px ¬¬Px
