-- ⦇ e₁ | e₂ | e₃ ⦈ = ⦇ e₁ ⦈ <|> (⦇ e₂ ⦈ <|> ⦇ e₃ ⦈), and ⦇⦈ = empty.
module AccIdiomAlternatives where
open import IBase
t : ⦇ (_+_ zero) nothing | suc (just one) | suc (just two) ⦈ ≡ just two
t = refl
e : ⦇⦈ ≡ nothing {Nat}
e = refl
