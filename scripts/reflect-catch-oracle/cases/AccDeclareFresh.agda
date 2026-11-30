module AccDeclareFresh where
open import ReflectCatchBase

-- A fresh name: `declareDef` succeeds and the first branch wins.
unquoteDecl g = catchTC (declNat g 4) (declNat g 3)

_ : g ≡ 4
_ = refl
