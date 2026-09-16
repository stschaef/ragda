-- `records-eta.inc` with `no-eta-equality` and `pattern` added to each record
-- and NOTHING else changed.  `diff records-eta.inc records-noeta.inc` must show
-- exactly three two-line insertions.
--
-- `pattern` is needed because `patternMatchingAllowed` refuses to split on a
-- `NoEta CopatternMatching` record's constructor at all; without it every row
-- would be rejected for the wrong reason and the suite would prove nothing.

record P : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    one : Bool
    two : Bool
open P

record Q (A : Set) : Set where
  no-eta-equality
  pattern
  constructor mkq
  field
    fst : A
    snd : Bool
open Q

record R : Set where
  no-eta-equality
  pattern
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
