-- An alias colliding with a module already in scope.  `bindModule` is
-- `Map.insertWith (flip List1.union)`, so it *appends* rather than replacing
-- or erroring; what happens next is a lookup question, and `agda` names the
-- row.
module AccAliasCollidesWithLocalModule where
module L where
  postulate y : Set
import AsLib as L
q : L.A
q = L.foo
