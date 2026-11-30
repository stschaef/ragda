{-# OPTIONS --cubical #-}
-- AccIxHITFreeCat's semantics with one path-constructor clause that
-- disagrees with the point clauses at its boundary: `⟦ e ⋆ₑ idₑ ⟧` is
-- `⟦ e ⟧`, not `h ∘ ⟦ e ⟧`.  IApply confluence over the covering clauses
-- rejects it.
module RejIxHITConfluence where
open import IxHITBase

module _ {V : Set} (E : V → V → Set) (F : V → Set)
         (ı : ∀ {A B} → E A B → F A → F B) (h : ∀ {A} → F A → F A)
         (isSetHom : ∀ {A B} → isSet (F A → F B)) where
  open Free E

  ⟦_⟧ : ∀ {A B} → Exp A B → F A → F B
  ⟦ ↑ x ⟧ = ı x
  ⟦ idₑ ⟧ = λ a → a
  ⟦ e ⋆ₑ e' ⟧ = λ a → ⟦ e' ⟧ (⟦ e ⟧ a)
  ⟦ ⋆ₑIdL e i ⟧ = ⟦ e ⟧
  ⟦ ⋆ₑIdR e i ⟧ = λ a → h (⟦ e ⟧ a)
  ⟦ ⋆ₑAssoc e f g i ⟧ = λ a → ⟦ g ⟧ (⟦ f ⟧ (⟦ e ⟧ a))
  ⟦ isSetExp e e' p q i j ⟧ =
    isSetHom ⟦ e ⟧ ⟦ e' ⟧ (λ k → ⟦ p k ⟧) (λ k → ⟦ q k ⟧) i j
