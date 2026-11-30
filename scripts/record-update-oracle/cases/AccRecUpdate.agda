module AccRecUpdate where
open import RecUpdateBase

r' : R
r' = record r { y = 5 }

_ : x r' ≡ 1
_ = refl

_ : y r' ≡ 5
_ = refl

-- Both fields given.
_ : record r { x = 9 ; y = 8 } ≡ record { x = 9 ; y = 8 }
_ = refl

-- Out of order, nothing omitted.
_ : x (record r { y = 0 ; x = 4 }) ≡ 4
_ = refl
