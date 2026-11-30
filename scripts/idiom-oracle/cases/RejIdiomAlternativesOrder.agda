-- The alternatives are tried left to right: the second, not the third, wins.
module RejIdiomAlternativesOrder where
open import IBase
t : ⦇ (_+_ zero) nothing | suc (just one) | suc (just two) ⦈ ≡ just three
t = refl
