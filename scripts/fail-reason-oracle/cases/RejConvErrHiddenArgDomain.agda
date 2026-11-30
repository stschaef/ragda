module RejConvErrHiddenArgDomain where
-- tag: UnequalTerms
-- ConvErrCtxDomain: the Pi types differ in hiding (a type comparison), but
-- the mismatch sits in an implicit argument of `idh`, so the flattened
-- error compares the `idh` terms at type Set.

postulate
  idh : {l : _} {A : Set l} {x : A} -> Set
  A : Set
  B : A -> Set

f : idh {x = {{x : A}} -> B x} -> idh {x = (x : A) -> B x}
f x = x
