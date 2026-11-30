module AccAbsurdUnusedParam where
open import AbsPolBase

-- `M.f`'s module parameter is Nonvariant, so the two sides are equal
-- without comparing `a` and `b` (1lab Data.List.Membership's shape).
test : ∀ {a b n} (i : Fin n) → M.f a n i ≡ M.f b n i
test i = refl
