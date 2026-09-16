module AccDisambiguatedByResult where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  instance
    C1 : C true  D
    C2 : C false D

-- Two candidates both match `C ?b D`, and this row is named from what `agda`
-- 2.9.0 actually does rather than from what "ambiguous" suggests: instance
-- search *checks* each candidate against the expected type, `C2` would make
-- `p mk : No`, so only `C1` survives and the file is accepted.  It was
-- written as a `Rej` row and the suite reported AGDA-MISMATCH, which is what
-- that verdict is for.
--
-- It is the sharpest `Acc` row here: a build that stopped at the first
-- candidate whose *head* matched would pick whichever of `C1`/`C2` its table
-- yields first and fail half the time, and one that refused on any tie fails
-- it always.
ok : Yes
ok = p mk
