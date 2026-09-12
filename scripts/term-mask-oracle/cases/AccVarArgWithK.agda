-- `RejVarArgNoK` with `--with-K`.  Byte for byte the same program; the flag
-- is the only difference, and both `agda` and this port flip their verdict.
--
-- With K nothing is masked, `y` is a proper subterm of `c y`, and the descent
-- the criterion needs is right there.  Without K it is masked away and the
-- same program is rejected.  Neither verdict is "wrong": this is the
-- bidirectional divergence `PORTING.md` rule 2 exists for, written down as two
-- exit codes.
--
-- A port that masks unconditionally — the lazy way to be sound — fails here.
-- A port that never masks fails `RejVarArgNoK`.  Passing both requires a
-- *writer* for `TerminationPolicy::without_k` as well as a reader, which is
-- the defect shape this project has shipped four times (`--irrelevance` had a
-- field, a `Default` and an accessor and no writer, so it could only ever
-- answer `true`).
{-# OPTIONS --with-K #-}
module AccVarArgWithK where

data D : Set where
  c : D -> D

data Id (A : Set) : Set -> Set1 where
  refl : Id A A

postulate p : Id D D

f : (X : Set) -> Id D X -> X -> D
f .D refl (c y) = f D p y
f .D refl y = y
