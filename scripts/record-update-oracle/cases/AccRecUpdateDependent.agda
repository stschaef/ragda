module AccRecUpdateDependent where
open import RecUpdateBase

p : Σ Nat Is1
p = 1 , is1

q : Σ Nat Is1
q = record p { fst = 1 }

_ : fst q ≡ 1
_ = refl
