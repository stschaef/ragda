module Main where

-- Named domains through an interface (FORMAT 27, ImgDom::name).  Before
-- it, a named domain made its module "not importable": Agda.Builtin.FromNat
-- and FromNeg, and with them every module importing them (all of cubical,
-- through Cubical.Foundations.Prelude), were re-checked from source by
-- every importer.  `expect-loaded` asserts they now load; the named
-- arguments below would resolve differently, or not at all, if the names
-- were dropped on the way.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.FromNat
open import Agda.Builtin.FromNeg
open import Agda.Builtin.FromString
open import Lib

t1 : pick {x = 3} {y = 1} ≡ 2
t1 = refl

t3 : skip {y = 4} ≡ 4
t3 = refl

t2 : from 5 ≡ 5
t2 = refl
