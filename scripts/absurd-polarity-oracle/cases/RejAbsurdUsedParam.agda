module RejAbsurdUsedParam where
open import AbsPolBase

-- `f`'s `n` is matched, so it is compared.
test : ∀ {a n m} (i : Fin n) (j : Fin m) → M.f a n i ≡ M.f a m j
test i j = refl
