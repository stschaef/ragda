-- Not the termination checker, but what stood between it and
-- `~/agda/test/Succeed/Issue906EtAl`'s `Issue4418` module.  A copattern clause
-- `r n .b` is checked at the projection's type applied to
-- `self = Def r (patternsToElims ip)` (`Rules/LHS.hs:1120`).  Upstream's `ip`
-- starts with the ambient context's variables, so `self` is `r X n`; this
-- port keeps the context out of `ip` and built `r n`, which no clause of `r`
-- matches, so `r n .a` never became `3` and `refl` was rejected.
module AccCopatternModuleSelf where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field
    a : Nat
    b : a ≡ 3
open R

module _ (X : Set) where
  r : Nat → R
  r n .a = 3
  r n .b = refl

-- Two parameters, and a parameter the clause mentions.
module _ (X : Set) (k : Nat) where
  s : Nat → R
  s n .a = 3
  s n .b = refl

  record S : Set where
    field
      c : Nat
      d : c ≡ k
  open S

  u : S
  u .c = k
  u .d = refl
