module AccPrivThenDirect where

open import Agda.Builtin.Equality
import PM.APriv
open import PM.B

x : T
x = PM.APriv.it

y : PM.APriv.it ≡ t
y = refl
