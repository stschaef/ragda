module AccDeclareClashCaught where
open import ReflectCatchBase

-- `f` already has a signature, so `declareDef` fails with
-- ClashingDefinition and the handler runs.
f : Nat
unquoteDef f = catchTC (declNat f 4) (defNat f 3)

_ : f ≡ 3
_ = refl
