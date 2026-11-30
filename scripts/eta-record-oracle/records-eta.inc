-- The record declarations, WITH eta-equality (the default for an inductive
-- record).  `records-noeta.inc` is this file with `no-eta-equality` and
-- `pattern` added to each record and NOTHING else changed; `diff` the two.
--
-- Every case body in `bodies/` is compiled twice, once against this file and
-- once against that one, so every row in the suite has a no-eta twin whose
-- only difference is the eta declaration.

record P : Set where
  constructor mk
  field
    one : Bool
    two : Bool
open P

record Q (A : Set) : Set where
  constructor mkq
  field
    fst : A
    snd : Bool
open Q

record R : Set where
  constructor mkr
  field
    inner : P
    flag  : Bool
open R

-- `f` takes the FIRST field, `g` the second.  A case tree that binds the
-- fields the other way round swaps every `f`/`g` verdict below.
f : P -> Bool
f (mk a b) = a

g : P -> Bool
g (mk a b) = b

-- A parameterised record: its projection takes the parameter *before* the
-- record value, so an eta expansion that applies the projection as a function
-- rather than as a `Proj` elimination is under-applied here.
fq : Q Bool -> Bool
fq (mkq a b) = a

-- Nested: two record splits in one case tree.
fr : R -> Bool
fr (mkr i b) = f i

-- A record split that is NOT the first argument, with a data split in front
-- of it, so the split position is not 0.
fsel : Bool -> P -> Bool
fsel true  (mk a b) = a
fsel false (mk a b) = b

-- A record split sharing a case tree with a catch-all on the *other*
-- argument, which is what `expandCatchAlls` duplicates and what the
-- `catchallBranch` kept alongside the eta branch is for.
fcat : P -> Bool -> Bool
fcat (mk a b) true = a
fcat p         c    = c
