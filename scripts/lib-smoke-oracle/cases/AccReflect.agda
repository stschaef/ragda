module AccReflect where

open import Smoke.Base
open import Smoke.Reflect

_ : iter 3 double 1 ≡ 8
_ = refl

_ : endo Bool
_ = λ b → b
