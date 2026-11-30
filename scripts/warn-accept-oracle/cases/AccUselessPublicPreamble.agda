-- No module header: the open is in the preamble, its `public` is ignored
-- (UselessPublicPreamble), and the names are still opened.
open import Agda.Builtin.Nat public

module _ where

n : Nat
n = zero
