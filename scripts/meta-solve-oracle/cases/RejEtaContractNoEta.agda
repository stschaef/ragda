-- Twin of AccEtaContractPiType with a no-eta-equality record: `(fst z ,
-- snd z)` is not `z`, the spine stays outside the pattern fragment, and agda
-- reports the meta unsolved.  Contracting a non-eta record is a WRONG-ACCEPT.
module RejEtaContractNoEta where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

record Prod (A B : Set) : Set where
  no-eta-equality
  constructor _,_
  field fst : A
        snd : B
open Prod

postulate A B C : Set

test : let X : (Prod A B → C) → (Prod A B → C)
           X = _
       in (x : Prod A B → C) → X (λ z → x (fst z , snd z)) ≡ x
test x = refl
