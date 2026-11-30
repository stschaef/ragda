-- The must-fail row for pattern `let`.
--
-- `let just x = m` is a single-clause match, and it is irrefutable only if
-- the type says so.  `Maybe` has a second constructor, so this clause does
-- not cover `nothing` and the binding has no meaning.  A port that treated
-- every `let` pattern as irrefutable -- that built the clause and skipped the
-- coverage obligation -- accepts this file and silently admits a value that
-- does not exist.
module RejLetPatRefutable where

data Tag : Set where
  a : Tag

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

test : Maybe Tag → Tag
test m = let just x = m in x
