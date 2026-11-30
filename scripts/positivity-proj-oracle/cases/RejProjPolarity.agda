-- The other consumer: `defArgOccurrences` -> polarity -> `compareElims`.
-- F's first argument is used only under a projection.  If the analysis
-- reported it `Unused`, polarity would make it `Nonvariant`, the conversion
-- checker would skip it, and `F a x ≡ F b x` would hold by refl.
module RejProjPolarity where

open import ProjCommon

F : Wrap → Bool → Set
F w true  = Ty w
F w false = Ty w → ⊥

test : (a b : Wrap) (x : Bool) → F a x ≡ F b x
test a b x = refl
