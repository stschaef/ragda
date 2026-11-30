module RejDeclareInstanceValue where
open import UnquoteInstanceBase

unquoteDecl i = declC iArg i 5

_ : val ≡ 6
_ = refl
