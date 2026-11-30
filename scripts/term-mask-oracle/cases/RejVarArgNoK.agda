-- **The `--without-K` / `--with-K` pair, in the one shape this port can
-- measure end to end.**  `AccVarArgWithK` is this file with one flag changed
-- and nothing else, and both binaries flip their verdict with it.
--
-- `f`'s third argument is declared at type `X`, a *variable*.  A variable is
-- not a `Def`, so it is neither `Datatype` nor `Record`, so `--without-K`
-- masks it (issue #1023).  Matching `refl : Id D X` silently converts that
-- argument to `D` and lets `c y` be matched against it — but the mask was
-- computed from the *declared* type, where the argument is still `X`.  So:
--
--   * masked (`--without-K`): `c y` gives no descent, no other column
--     decreases, and the block is rejected.  `agda` 2.9.0 reports
--     `[TerminationIssue]` on exactly this call.
--   * unmasked (`--with-K`): `y` is a proper subterm of `c y`, the diagonal
--     has a `Decr 1`, and the block is accepted.
--
-- This is the shape issue #1023's own test uses (`~/agda/test/Fail/Issue1023`,
-- reproduced here as `RejNooNoK`), stripped of the `mutual` block whose sort
-- metas this port cannot yet resolve during call extraction — so unlike
-- `RejNooNoK` it reaches a real `TerminationIssue` rather than exit 86, and
-- the mask is therefore *demonstrated* rather than merely not-contradicted.
--
-- Neither half is an over-approximation of the other.  Get the mask wrong in
-- the unmasking direction and the accompanying `Fail/Issue1023` — same shape,
-- with `wrap`/`iso` arranged so the recursion is genuinely non-terminating —
-- exits 0, and its last line is a closed inhabitant of the empty type.
{-# OPTIONS --without-K #-}
module RejVarArgNoK where

data D : Set where
  c : D -> D

data Id (A : Set) : Set -> Set1 where
  refl : Id A A

postulate p : Id D D

f : (X : Set) -> Id D X -> X -> D
f .D refl (c y) = f D p y
f .D refl y = y
