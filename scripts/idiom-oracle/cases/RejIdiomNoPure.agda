-- `pure` not in scope: [IdiomBracketError].
module RejIdiomNoPure where
open import IBase hiding (pure)
t : ⦇ suc (just one) ⦈ ≡ just two
t = refl
