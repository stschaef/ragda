{-# OPTIONS --cubical #-}
-- The trX-trX clause (createMissingTrXTrXClause).  No closed term reaches
-- it: `transp` at `_≡_` of a `transpX-_≡_` value goes through trD's trX
-- clause, which only builds `transpX (…) (φ' ∨ ~ j) (transpX (…) j refl)`
-- in the side of an `hcomp` at face φ, the transport's own face.  With φ = i
-- free, `f₁ (v i)` is an hcomp at S¹ whose side runs `f₁` on that nested
-- value, and comparing it with `f₂ (v i)` compares the sides: without the
-- clause they are the stuck `f₁ (transpX …)` and `f₂ (transpX …)`.
module AccTrXTrXOpen where
open import TrXBase

f₁ f₂ : {y : S¹} → base ≡ y → S¹
f₁ refl = base
f₂ refl = base

v : (i : I) → base ≡ loop (~ i)
v i = transp (λ j → base ≡ loop (j ∧ ~ i)) i (pathToEq loop)

test : (i : I) → f₁ (v i) ≡ f₂ (v i)
test i = refl
