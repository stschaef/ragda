module AccDeclareInstance where
open import UnquoteInstanceBase

-- `declareDef (argI i)` registers `i` as an instance (Unquote.hs:1009).
unquoteDecl i = declC iArg i 5

_ : val ≡ 5
_ = refl
