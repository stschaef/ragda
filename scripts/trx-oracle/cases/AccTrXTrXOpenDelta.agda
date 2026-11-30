{-# OPTIONS --cubical #-}
-- AccTrXTrXOpen with arguments after the path whose types mention its
-- index, so that trX-trX's mkComp transports them (covFillTele) before
-- the recursive calls.
module AccTrXTrXOpenDelta where
open import TrXBase

g₁ g₂ : {y : S¹} → base ≡ y → (Flip y → S¹) → Flip base → S¹
g₁ refl k b = k b
g₂ refl k b = k b

v : (i : I) → base ≡ loop (~ i)
v i = transp (λ j → base ≡ loop (j ∧ ~ i)) i (pathToEq loop)

test : (i : I) (k : Flip (loop (~ i)) → S¹) → g₁ (v i) k true ≡ g₂ (v i) k true
test i k = refl
