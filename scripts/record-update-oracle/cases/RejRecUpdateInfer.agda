module RejRecUpdateInfer where
open import RecUpdateBase

r' : _
r' = record r { x = 6 }

_ : y r' ≡ 6
_ = refl
