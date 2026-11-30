-- A nothing argument makes the whole application nothing.
module RejIdiomAppValue where
open import IBase
t : ⦇ _+_ (just one) nothing ⦈ ≡ just one
t = refl
