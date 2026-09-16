-- A *parameterised* record, so `isDataOrRecordType`'s record arm has to take
-- **all** the applied arguments as parameters (upstream's
-- `pars = mustAllApplyElims es`) and leave no indices.  A port that reused the
-- `data` arm's `take n_pars` split here would hand `disambiguateConstructor` a
-- short parameter list and `piApply` would not strip the constructor's binders.
module AccRecordParams where

data Bool : Set where
  true false : Bool

record Pair (A : Set) (B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

swapFst : Pair Bool Bool → Bool
swapFst (a , b) = b

flip : {A B : Set} → Pair A B → Pair B A
flip (a , b) = b , a
