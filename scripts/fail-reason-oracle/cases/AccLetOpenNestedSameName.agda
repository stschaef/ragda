module AccLetOpenNestedSameName where
-- The let-bound `open` resolves before opening too.

module M where
  module M where
    postulate T : Set

postulate U : Set

y : Set
y = let open M in U
