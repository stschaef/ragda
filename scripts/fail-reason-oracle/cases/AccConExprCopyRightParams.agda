module AccConExprCopyRightParams where
-- The twin of RejConExprCopyWrongParams: at `M.P Bool tt` the copy from
-- `open M Bool` fits, and the field it builds is the one given (refl).

data Bool : Set where
  true false : Bool

data Unit : Set where
  tt : Unit

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

module M (A : Set) where
  data P : Unit -> Set where
    tt : A -> P tt
  get : {u : Unit} -> P u -> A
  get (tt a) = a

open M Bool using (tt)

good : M.P Bool tt
good = tt false

_ : M.get Bool good == false
_ = refl
