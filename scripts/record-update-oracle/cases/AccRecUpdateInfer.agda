module AccRecUpdateInfer where
open import RecUpdateBase

-- The target is a meta: checkRecordUpdate's tryInfer.
r' : _
r' = record r { x = 6 }

_ : x r' ≡ 6
_ = refl

_ : y r' ≡ 2
_ = refl
