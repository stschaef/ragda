module D where
open import A
open import Foo.C
open import B
ok : three == s (s (s z))
ok = refl
