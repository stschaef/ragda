module RejUnboundGetType where
open import ReflectCatchBase

unquoteDecl g = catchTC (getType g >> declNat g 4) (declNat g 3)

_ : g ≡ 4
_ = refl
