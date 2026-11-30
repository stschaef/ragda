module RejConvErrHiddenArgCodomain where
-- tag: UnequalTerms
-- The codomains `B` and `C` differ (a type comparison under ConvCod),
-- inside an implicit argument of `idh`.

postulate
  idh : {l : _} {A : Set l} {x : A} -> Set
  A B C : Set

f : idh {x = A -> B} -> idh {x = A -> C}
f x = x
