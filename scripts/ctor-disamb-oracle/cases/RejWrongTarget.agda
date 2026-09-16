-- No alternative targets the expected type.  `agda` reports
-- `ConstructorDoesNotTargetGivenType`; this port refuses (86).  Either way it
-- must not be exit 0 — a port that "disambiguated" by taking the only
-- alternative it could look up would accept this.
module RejWrongTarget where

data A : Set where
  c : A

data B : Set where
  c : B

data C : Set where
  mkC : C

bad : C
bad = c
