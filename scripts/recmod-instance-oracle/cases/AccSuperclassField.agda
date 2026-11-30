module AccSuperclassField where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

record Sub (b : Bool) (A : Set) : Set where
  field
    instance super : C b A
    q : A → T b

open Sub {{...}}

data D : Set where
  mk : D

postulate
  instance SubD : Sub true D

-- The superclass shape, and it reads **OVER-REJECT** on purpose.
--
-- `rules::record` refuses a record with an `instance` field, because upstream
-- registers it as an instance candidate and this port does not, and a lost
-- candidate is not the safe direction: it is the candidate that would have
-- *stalled* the search, so losing it lets a competing one win outright.
-- `test/Fail/Issue8215` is exit 0 without that refusal -- measured on this
-- build, while implementing `open R {{...}}`, which is what made that file
-- reachable at all.
--
-- The row exists so the refusal is measured rather than assumed, and so that
-- porting `Rules/Record.hs:633`'s `addTypedInstance` (plus the nested search
-- postponing where it now raises `[InstanceNoCandidate]`) has a row to turn
-- green.
ok : Yes
ok = q mk
