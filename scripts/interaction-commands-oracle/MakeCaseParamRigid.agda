-- Splitting an equation between a pattern variable and a module parameter:
-- upstream's split has the parameter in its context, so the variable is
-- solved (.x, test/interaction/Issue3964).  This port's split clause holds
-- the parameters flexibly, so it refuses (KNOWN-OVER-REJECT) rather than
-- print a clause with the parameter instantiated.
-- Must-fail: without the refusal the split answers (.z , refl) (z , refl).
module MakeCaseParamRigid {X : Set} {x : X} where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

test : (p q : Σ X (x ≡_)) → p ≡ q
test (.x , refl) (z , q) = {!!}
