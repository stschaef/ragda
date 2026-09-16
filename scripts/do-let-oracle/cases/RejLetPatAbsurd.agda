-- An absurd pattern is not a pattern a `let` may bind: `allowedPat` rules it
-- out syntactically, and for a good reason -- there is no right-hand side it
-- could be given.
module RejLetPatAbsurd where

data Empty : Set where

data Tag : Set where
  a : Tag

test : Empty → Tag
test e = let () = e in a
