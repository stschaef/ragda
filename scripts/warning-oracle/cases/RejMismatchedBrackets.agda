module RejMismatchedBrackets where

-- `{{` closed by `⦄`: the parser's MismatchedBrackets, in errorWarnings
-- (Options/Warnings.hs:207).  The parser's warnings used to be dropped, and
-- this file exited 0.
postulate
  A : Set
  f : {{ a : A ⦄ → A
