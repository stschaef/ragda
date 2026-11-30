{-# OPTIONS --cubical #-}
-- AccIxHITFreeCat's `run` along the associativity path, answered with the
-- edges in the wrong order.
module RejIxHITFreeCatValue where
open import IxHITBase

module _ {V : Set} (E : V → V → Set) (F : V → Set)
         (ı : ∀ {A B} → E A B → F A → F B)
         (isSetF : ∀ {A} → isSet (F A)) where
  open Free E

  run : ∀ {A B} → F A → Exp A B → F B
  run a (↑ x) = ı x a
  run a idₑ = a
  run a (e ⋆ₑ e') = run (run a e) e'
  run a (⋆ₑIdL e i) = run a e
  run a (⋆ₑIdR e i) = run a e
  run a (⋆ₑAssoc e f g i) = run (run (run a e) f) g
  run a (isSetExp e e' p q i j) =
    isSetF (run a e) (run a e') (λ k → run a (p k)) (λ k → run a (q k)) i j

  test : ∀ {A} (x y : E A A) (a : F A) (i : I)
       → run a (⋆ₑAssoc (↑ x) idₑ (↑ y) i) ≡ ı x (ı y a)
  test x y a i = λ _ → ı y (ı x a)
