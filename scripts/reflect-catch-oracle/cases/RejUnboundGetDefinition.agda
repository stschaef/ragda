module RejUnboundGetDefinition where
open import ReflectCatchBase

unquoteDecl h = catchTC (getDefinition h >> declNat h 4) (declNat h 3)

_ : h ≡ 4
_ = refl
