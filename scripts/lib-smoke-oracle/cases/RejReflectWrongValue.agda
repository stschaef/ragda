module RejReflectWrongValue where

open import Smoke.Base
open import Smoke.Reflect

_ : iter 3 double 1 ≡ 6
_ = refl
