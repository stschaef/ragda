data Bool : Set where
  true  : Bool
  false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

-- The discriminator.  `w : T e` typechecks iff `e` reduces to `true`;
-- `w : S e` iff it reduces to `false`.  This is how a case sees *which*
-- candidate instance search chose, rather than only that it chose one.
T : Bool -> Set
T true  = Unit
T false = Empty

S : Bool -> Set
S true  = Empty
S false = Unit

data List (A : Set) : Set where
  nil  : List A
  cons : A -> List A -> List A

-- The class is a `data`, not a `record`, and `meth` matches on it rather than
-- projecting.  Two things this suite must not measure: `record { … }`
-- expressions (`Rules/Record.hs`, not ported) and record-module instance
-- opening (`C.RecordModuleInstance`, a scope-checker deviation).  A one-field
-- datatype is the same test of instance *search* with neither of them in it.
data Cls (A : Set) : Set where
  cls : (A -> Bool) -> Cls A

meth : {A : Set} {{c : Cls A}} -> A -> Bool
meth {{cls f}} x = f x
