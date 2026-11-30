{-# OPTIONS --cubical #-}
-- Free.Category's semantics, matched with variable indices: point
-- constructors, path constructors (IApplyP patterns, IApply confluence over
-- the covering clauses) and the squash, into endofunctions, where the laws
-- hold definitionally.  The values are checked by refl, on constructors and
-- along the paths.
module AccIxHITFreeCat where
open import IxHITBase

module _ {V : Set} (E : V → V → Set) (F : V → Set)
         (ı : ∀ {A B} → E A B → F A → F B)
         (isSetF : ∀ {A} → isSet (F A))
         (isSetHom : ∀ {A B} → isSet (F A → F B)) where
  open Free E

  ⟦_⟧ : ∀ {A B} → Exp A B → F A → F B
  ⟦ ↑ x ⟧ = ı x
  ⟦ idₑ ⟧ = λ a → a
  ⟦ e ⋆ₑ e' ⟧ = λ a → ⟦ e' ⟧ (⟦ e ⟧ a)
  ⟦ ⋆ₑIdL e i ⟧ = ⟦ e ⟧
  ⟦ ⋆ₑIdR e i ⟧ = ⟦ e ⟧
  ⟦ ⋆ₑAssoc e f g i ⟧ = λ a → ⟦ g ⟧ (⟦ f ⟧ (⟦ e ⟧ a))
  ⟦ isSetExp e e' p q i j ⟧ =
    isSetHom ⟦ e ⟧ ⟦ e' ⟧ (λ k → ⟦ p k ⟧) (λ k → ⟦ q k ⟧) i j

  -- The same semantics with the split on a later argument, after one whose
  -- type mentions an index.
  run : ∀ {A B} → F A → Exp A B → F B
  run a (↑ x) = ı x a
  run a idₑ = a
  run a (e ⋆ₑ e') = run (run a e) e'
  run a (⋆ₑIdL e i) = run a e
  run a (⋆ₑIdR e i) = run a e
  run a (⋆ₑAssoc e f g i) = run (run (run a e) f) g
  run a (isSetExp e e' p q i j) =
    isSetF (run a e) (run a e') (λ k → run a (p k)) (λ k → run a (q k)) i j

  test1 : ∀ {A B C} (x : E A B) (y : E B C) (a : F A)
        → ⟦ ((↑ x) ⋆ₑ idₑ) ⋆ₑ (↑ y) ⟧ a ≡ ı y (ı x a)
  test1 x y a = λ _ → ı y (ı x a)

  test2 : ∀ {A B} (x : E A B) (i : I) → ⟦ ⋆ₑIdL (↑ x) i ⟧ ≡ ı x
  test2 x i = λ _ → ı x

  test3 : ∀ {A B C} (x : E A B) (y : E B C) (a : F A) (i : I)
        → run a (⋆ₑAssoc (↑ x) idₑ (↑ y) i) ≡ ı y (ı x a)
  test3 x y a i = λ _ → ı y (ı x a)

  test4 : ∀ {A B} (x : E A B) (a : F A) → run a (idₑ ⋆ₑ (↑ x)) ≡ ⟦ ↑ x ⟧ a
  test4 x a = λ _ → ı x a
