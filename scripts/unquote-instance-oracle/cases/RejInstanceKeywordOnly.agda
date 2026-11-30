module RejInstanceKeywordOnly where
open import UnquoteInstanceBase

-- The `instance` keyword on the unquoteDecl does not by itself make `i` an
-- instance: only `declareDef (argI i)` does (checkUnquoteDecl ignores it).
instance
  unquoteDecl i = declC vArg i 5

_ : val ≡ 5
_ = refl
