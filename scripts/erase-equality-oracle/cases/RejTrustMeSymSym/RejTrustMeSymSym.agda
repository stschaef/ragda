-- test/Fail/TrustMe.agda without Common.Equality: at distinct postulates
-- primTrustMe does not evaluate to refl, so sym (sym eq) is stuck.
module RejTrustMeSymSym where

open import Agda.Builtin.Equality
open import Agda.Builtin.TrustMe

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

postulate
  A   : Set
  x y : A

eq : x ≡ y
eq = primTrustMe

does-not-evaluate-to-refl : sym (sym eq) ≡ eq
does-not-evaluate-to-refl = refl
