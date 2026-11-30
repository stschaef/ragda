module RejRecUpdateOld where
open import RecUpdateBase

r' : R
r' = record r { y = 5 }

_ : y r' ≡ 2
_ = refl
