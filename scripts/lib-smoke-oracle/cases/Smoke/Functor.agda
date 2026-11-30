-- Helper (not a row): functors between categories, with private module
-- aliases for the two categories and composition by record expression.
module Smoke.Functor where

open import Smoke.Base
open import Smoke.Category

private
  variable
    o ℓ e o′ ℓ′ e′ o″ ℓ″ e″ : Level

record Functor (C : Category o ℓ e) (D : Category o′ ℓ′ e′) : Set (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′) where
  private module C = Category C
  private module D = Category D

  field
    F₀ : C.Obj → D.Obj
    F₁ : ∀ {A B} (f : A C.⇒ B) → F₀ A D.⇒ F₀ B

    identity     : ∀ {A} → F₁ (C.id {A}) D.≈ D.id
    homomorphism : ∀ {X Y Z} {f : X C.⇒ Y} {g : Y C.⇒ Z} → F₁ (g C.∘ f) D.≈ F₁ g D.∘ F₁ f
    F-resp-≈     : ∀ {A B} {f g : A C.⇒ B} → f C.≈ g → F₁ f D.≈ F₁ g

  ₀ = F₀
  ₁ = F₁

idF : {C : Category o ℓ e} → Functor C C
idF {C = C} = record
  { F₀           = λ x → x
  ; F₁           = λ f → f
  ; identity     = refl≈
  ; homomorphism = refl≈
  ; F-resp-≈     = λ p → p
  }
  where open Category C
        open Equiv

infixr 9 _∘F_
_∘F_ : {C : Category o ℓ e} {D : Category o′ ℓ′ e′} {E : Category o″ ℓ″ e″}
     → Functor D E → Functor C D → Functor C E
_∘F_ {C = C} {D = D} {E = E} F G = record
  { F₀           = λ x → F.₀ (G.₀ x)
  ; F₁           = λ f → F.₁ (G.₁ f)
  ; identity     = E.Equiv.trans≈ (F.F-resp-≈ G.identity) F.identity
  ; homomorphism = E.Equiv.trans≈ (F.F-resp-≈ G.homomorphism) F.homomorphism
  ; F-resp-≈     = λ p → F.F-resp-≈ (G.F-resp-≈ p)
  }
  where
  module C = Category C
  module D = Category D
  module E = Category E
  module F = Functor F
  module G = Functor G

-- Maybe as an endofunctor on Sets, by pattern-matching lambdas.
MaybeF : ∀ {a} → Functor (Sets a) (Sets a)
MaybeF = record
  { F₀           = Maybe
  ; F₁           = map
  ; identity     = λ { nothing → refl ; (just _) → refl }
  ; homomorphism = λ { nothing → refl ; (just _) → refl }
  ; F-resp-≈     = λ p → λ { nothing → refl ; (just x) → cong just (p x) }
  }
  where
  map : ∀ {a} {A B : Set a} → (A → B) → Maybe A → Maybe B
  map f nothing  = nothing
  map f (just x) = just (f x)
