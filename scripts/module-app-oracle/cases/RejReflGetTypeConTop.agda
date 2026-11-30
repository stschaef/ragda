-- getType/getDefinition/quoteTerm under module parameters: agda 2.9.0
-- answers 4 here.  Twin pair: AccReflGetTypeConTop (= 4) / RejReflGetTypeConTop (= 5).
module RejReflGetTypeConTop where
open import ReflKit
module M (A : Set) (a : A) where
  data D (x : A) : Set where
    c : D x
  record R (x : A) : Set where
    constructor mk
    field f : A
  g : A → A
  g y = y
t : arityT M.mk ≡ 5
t = refl
