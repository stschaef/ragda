-- `checkMatchingAllowed`'s second arm: a `no-eta-equality` record that was not
-- declared `pattern` cannot be matched on either (`SplitOnNonEtaRecord`).  Its
-- twin is `AccNoEtaPatternSplit`, which differs from it only by the `pattern`
-- keyword — so the pair pins `patternMatchingAllowed`'s `NoEta p` payload and
-- not merely the `YesEta`/`NoEta` bit.
module RejNoEtaSplit where

data Bool : Set where
  true false : Bool

record Wrap : Set where
  no-eta-equality
  constructor wrap
  field
    un : Bool

open Wrap

get : Wrap → Bool
get (wrap b) = b
