-- Succeed/Issue858: an irrelevant with-expression is inferred in an
-- irrelevant context (inferExprForWith's applyRelevanceToContext,
-- Rules/Term.hs:1943), and bound irrelevantly in the with-function.
module AccWithIrr where

module _ (A B : Set) (recompute : .B → .{{A}} → B) where

  _$_ : .(A → B) → .A → B
  f $ x with .{f} | .(f x) | .{{x}}
  ... | y = recompute y

module _ (A B : Set) (recompute : ..B → ..{{A}} → B) where

  _$'_ : ..(A → B) → ..A → B
  f $' x with ..{f} | ..(f x) | ..{{x}}
  ... | y = recompute y
