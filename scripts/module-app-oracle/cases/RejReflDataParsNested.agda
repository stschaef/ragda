-- getType/getDefinition/quoteTerm under module parameters: agda 2.9.0
-- answers 1 here.  Twin pair: AccReflDataParsNested (= 1) / RejReflDataParsNested (= 2).
module RejReflDataParsNested where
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
   t : npars D ≡ 2
   t = refl
