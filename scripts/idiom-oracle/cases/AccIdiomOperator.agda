-- An operator application inside the brackets: appViewM's OpApp arm.
module AccIdiomOperator where
open import IBase
t : ⦇ just one + just two ⦈ ≡ just three
t = refl
