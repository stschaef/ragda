{-# OPTIONS --cubical-compatible #-}
-- KNOWN-OVER-REJECT: introData's split emits UnsupportedIndexedMatch under
-- --cubical-compatible (Coverage.hs:1082), and that warning is printed after
-- the give; this port does not emit it, so Cmd_intro refuses here.
open import Agda.Builtin.Equality

foo : ∀ {ℓ} {X : Set ℓ} {x : X} → _≡_ {A = x ≡ x} (refl {x = x}) (refl {x = x})
foo = {!!}
