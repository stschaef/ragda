module AccRecUpdateHidden where
open import RecUpdateBase

-- A hidden field given explicitly in the update.
h' : H
h' = record h { k = 9 ; m = 4 }

_ : k h' ≡ 9
_ = refl

_ : m h' ≡ 4
_ = refl
