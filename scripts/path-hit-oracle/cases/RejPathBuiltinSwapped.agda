{-# OPTIONS --cubical #-}
module RejPathBuiltinSwapped where
open import Agda.Primitive.Cubical

-- verifyPath: PATH must be λ {l} {A} → PathP {l} (λ _ → A), not its
-- reverse.  Bound to the swapped one, pathView would read y as the left
-- endpoint.
_≡_ : ∀ {ℓ} {A : Set ℓ} → A → A → Set ℓ
_≡_ {A = A} x y = PathP (λ _ → A) y x

{-# BUILTIN PATH _≡_ #-}
