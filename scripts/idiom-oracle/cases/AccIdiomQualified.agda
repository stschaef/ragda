-- Lying.⦇ e ⦈ uses Lying.pure, which returns nothing.
module AccIdiomQualified where
open import IBase
import Lying
t : Lying.⦇ suc (just one) ⦈ ≡ nothing
t = refl
