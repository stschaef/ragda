-- Succeed/EtaContractToMillerPattern, minimised.  isType_'s A.Pi arm
-- instantiateFulls the codomain (Rules/Term.hs:133), whose etaOnce
-- (Reduce.hs:1629) contracts `λ z → x (fst z , snd z)` to `x`, so the clause
-- meets `X x == x`, a Miller pattern, and `X := λ y → y` is forced.
module AccEtaContractPiType where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

record Prod (A B : Set) : Set where
  constructor _,_
  field fst : A
        snd : B
open Prod

postulate A B C : Set

test : let X : (Prod A B → C) → (Prod A B → C)
           X = _
       in (x : Prod A B → C) → X (λ z → x (fst z , snd z)) ≡ x
test x = refl
