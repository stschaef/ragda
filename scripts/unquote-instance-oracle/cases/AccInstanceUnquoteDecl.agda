module AccInstanceUnquoteDecl where
open import UnquoteInstanceBase

-- The `instance` keyword on an unquoteDecl (1Lab.Reflection.Deriving.Show).
instance
  unquoteDecl i = declC iArg i 5

_ : val ≡ 5
_ = refl
