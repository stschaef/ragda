module RejDataConInstAmbig where

-- A data `instance` constructor and a postulated instance at the same
-- head: two candidates with different solutions, so the goal is ambiguous
-- upstream.  With the constructor missing from the instance table the
-- postulate is the *unique* candidate and the file is accepted: a wrong
-- accept, not merely a false reject.

data D : Set where
  instance
    b : D
  a : D

postulate
  instance p : D

get : {{d : D}} → D
get {{d}} = d

x : D
x = get
