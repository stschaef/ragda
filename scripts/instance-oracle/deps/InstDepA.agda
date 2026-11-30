-- Imported by the scope rows (`*OutOfScope*`, `*InScope*`): an instance
-- `top` that a re-exporting module may or may not pass on.
module InstDepA where

data B2 : Set where
  yes no : B2

record Box : Set where
  constructor box
  field val : B2

instance
  top : Box
  top = box yes

get : {{b : Box}} -> B2
get {{box v}} = v
