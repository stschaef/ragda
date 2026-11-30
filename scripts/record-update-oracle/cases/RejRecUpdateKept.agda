module RejRecUpdateKept where
open import RecUpdateBase

r' : R
r' = record r { y = 5 }

-- The omitted field keeps the old value, 1, not the new one.
_ : x r' ≡ 5
_ = refl
