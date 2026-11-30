-- Twin of AccEtaContractPiType whose pair is `(snd z , fst z)`: the swap is
-- not `z`, so nothing contracts, the spine is not a pattern, and agda
-- reports the meta unsolved.  An etaContractRecord that ignores which field
-- each argument projects turns this into a WRONG-ACCEPT.
module RejEtaContractSwapped where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

record Prod (A B : Set) : Set where
  constructor _,_
  field fst : A
        snd : B
open Prod

postulate A C : Set

test : let X : (Prod A A → C) → (Prod A A → C)
           X = _
       in (x : Prod A A → C) → X (λ z → x (snd z , fst z)) ≡ x
test x = refl
