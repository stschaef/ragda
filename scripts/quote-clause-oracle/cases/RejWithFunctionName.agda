module RejWithFunctionName where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f n with n
... | zero = zero
... | suc m = m

-- A with-function's fresh number is not reproduced; ragda gave with-10 where agda gives with-14.
_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (def RejWithFunctionName.with-10 vrw:(var 0 []) ∷ vrw:(var 0 []) ∷ [])) ∷ []"
_ = refl
