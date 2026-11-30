module RejUsingNoEta where

open import UsingBase

-- A record without eta (and not declared `pattern`) cannot be matched on:
-- SplitOnNonEtaRecord.
get : NoEta → Nat
get r using mk n ← r = n
