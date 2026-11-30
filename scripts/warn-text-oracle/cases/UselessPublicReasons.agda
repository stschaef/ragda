-- UselessPublic (uselessPublic, ConcreteToAbstract.hs:382): the three
-- reasons of Pretty/Warning.hs:284-289.  No module header, so the first two
-- opens are in the preamble.
open import Agda.Builtin.Nat public

import Agda.Builtin.Bool as B

open B public

module _ where

open import Agda.Builtin.Equality public -- no warning

test-let : Set₁
test-let = let open B public in Set

test-letm : Set₁
test-letm = let open module C = B public in Set

import Agda.Builtin.Bool as Bool public

module C = B public
