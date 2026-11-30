module RejDeclareInstanceAmbiguous where
open import UnquoteInstanceBase

-- Two candidates with different values: ambiguous.  Without the unquoted
-- one in the instance table, `c2` would be unique and this would check.
unquoteDecl i = declC iArg i 6

instance
  c2 : C
  c2 = mk 5

_ : val ≡ 5
_ = refl
