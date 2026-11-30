-- getType/getDefinition/quoteTerm under module parameters: agda 2.9.0
-- answers 3 here.  Twin pair: AccReflDataParsTop (= 3) / RejReflDataParsTop (= 4).
module AccReflDataParsTop where
open import ReflKit
module M (A : Set) (a : A) where
  data D (x : A) : Set where
    c : D x
  record R (x : A) : Set where
    constructor mk
    field f : A
  g : A → A
  g y = y
t : npars M.D ≡ 3
t = refl
