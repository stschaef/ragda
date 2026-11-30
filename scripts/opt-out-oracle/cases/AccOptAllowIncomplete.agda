{-# OPTIONS --allow-incomplete-matches #-}
module AccOptAllowIncomplete where
open import Agda.Builtin.Nat
-- incompleteMatchWarnings leaves the warning set (Options/Base.hs:819): the
-- partial function is accepted, as under NON_COVERING.
f : Nat → Nat
f zero = zero
