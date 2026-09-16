-- `RejNoEtaSplit` plus the `pattern` keyword and nothing else: the record still
-- has no eta, but `patternMatchingAllowed (NoEta PatternMatching)` is `True`, so
-- the split is allowed.  A port that read only the `YesEta`/`NoEta` bit refuses
-- this one; a port that read only the payload accepts `RejNoEtaSplit`.
module AccNoEtaPatternSplit where

data Bool : Set where
  true false : Bool

record Wrap : Set where
  no-eta-equality
  pattern
  constructor wrap
  field
    un : Bool

open Wrap

get : Wrap → Bool
get (wrap b) = b
