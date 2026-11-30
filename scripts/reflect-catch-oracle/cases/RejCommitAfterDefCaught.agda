module RejCommitAfterDefCaught where
open import ReflectCatchBase

-- commitTC after a declaration: CommitAfterDef, not for catchTC.
unquoteDecl g = catchTC (declNat g 1 >> commitTC) (declNat g 2)

_ : g ≡ 2
_ = refl
