module Main where

open import L

-- Must be REJECTED (agda 2.9.0: UnequalTerms, f is opaque here).
--
-- Before FORMAT_VERSION 21 an image stored `defOpaque` as the writing run's
-- block index, so the imported L.f arrived as `OpaqueDef 0`, and in a warm
-- run that index belongs to the first block *this* module declares -- the
-- block below.  A module-application copy of L (M.f, M.f-is-1) carries the
-- same stale index.  Nothing here may unfold f or M.f: neither is in this
-- block's unfolding set, whichever block number they claim.
module M = L

opaque
  g : Nat
  g = 2

  bad : M.f ≡ 1
  bad = refl
