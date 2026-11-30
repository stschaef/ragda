-- getType/getDefinition/quoteTerm under module parameters: agda 2.9.0
-- answers 2 here.  Twin pair: AccReflQuoteConArgs (= 2) / RejReflQuoteConArgs (= 3).
module AccReflQuoteConArgs where
open import ReflKit
module M (A : Set) (a : A) where
  data D (x : A) : Set where
    c : D x
  record R (x : A) : Set where
    constructor mk
    field f : A
  g : A → A
  g y = y
  t : nargsOf (quoteTerm (c {a})) ≡ 2
  t = refl
