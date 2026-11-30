-- getType/getDefinition/quoteTerm under module parameters: agda 2.9.0
-- answers 2 here.  Twin pair: AccReflGetTypeProj (= 2) / RejReflGetTypeProj (= 3).
module AccReflGetTypeProj where
open import ReflKit
module O (A : Set) where
 module M (a : A) where
   data D (x : A) : Set where
     c : D x
   record R (x : A) : Set where
     constructor mk
     field f : A
   g : A → A
   g y = y
   t : arityT R.f ≡ 2
   t = refl
