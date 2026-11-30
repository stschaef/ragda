module Main where
open import L

-- `f ?d = z` is solved only by inverting `f` (`useInjectivity`), which needs
-- `L.f`'s `funInv` to travel with the interface.  Without it the import
-- loaded from an image is `NotInjective`, `?d` stays open, and the warm run
-- differs from the cold one.
postulate
  P : N → Set
  x : P z

g : {d : D} → P (f d) → D
g {d} _ = d

test : D
test = g x

-- And the inversion picked the right clause: `test` is `a`.
check : test ≡ a
check = refl
