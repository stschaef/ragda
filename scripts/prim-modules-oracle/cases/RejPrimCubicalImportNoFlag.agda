{-# OPTIONS --safe #-}
-- #8587: a module without a cubical option may not import the cubical
-- primitives, even though importPrimitiveModules has already loaded them.
module RejPrimCubicalImportNoFlag where
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical public
open import Agda.Builtin.Unit
bad-path : ∀ {ℓ A} (x y : A) → PathP {ℓ} _ x y
bad-path x y i = y
data ⊥ : Set where
⊥-intro : ⊥
⊥-intro = primTransp (λ i → bad-path ⊤ ⊥ i) i0 tt
