module RejDeclareClashCaught where
open import ReflectCatchBase

-- The first branch fails at `declareDef`, so `f` is 3, not 4.
f : Nat
unquoteDef f = catchTC (declNat f 4) (defNat f 3)

_ : f ≡ 4
_ = refl
