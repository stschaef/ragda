-- The unqualified pure would give just two; the qualified brackets must not
-- use it.
module RejIdiomQualified where
open import IBase
import Lying
t : Lying.⦇ suc (just one) ⦈ ≡ just two
t = refl
