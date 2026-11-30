-- `where` clauses are not allowed in `let` bindings
-- (`NotAValidLetBinding.WhereClausesNotAllowed`).
module RejLetWhere where

data Tag : Set where
  a b : Tag

test : Tag
test = let f x = h x
             where h : Tag → Tag
                   h n = b
       in f a
