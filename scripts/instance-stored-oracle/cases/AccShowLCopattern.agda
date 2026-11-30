module AccShowLCopattern where
open import Agda.Builtin.Nat

record Show (A : Set) : Set where
  constructor mk
  field
    shows : A → Nat
open Show ⦃ ... ⦄

data L (A : Set) : Set where
  [] : L A
  _∷_ : A → L A → L A

instance
  ShowL : ∀ {A} ⦃ _ : Show A ⦄ → Show (L A)
go : ∀ {A} ⦃ _ : Show A ⦄ → L A → Nat

ShowL .Show.shows = go

go [] = 0
go (x ∷ xs) = shows x + shows xs
