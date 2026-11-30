module EraseEquality where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Erase

e : {A : Set} {x y : A} → x ≡ y → x ≡ y
e = primEraseEquality
