-- The parity direction of the polarity rows: H's second argument really is
-- unused, so agda makes it `Nonvariant` and skips it.  The first argument
-- occurs under a projection and must NOT be skipped (see RejProjPolarity);
-- here it is the same on both sides.
module AccPolarityUnusedBesideProj where

open import ProjCommon

H : Wrap → Wrap → Bool → Set
H w v true  = Ty w
H w v false = ⊥

test : (a b c : Wrap) (x : Bool) → H a b x ≡ H a c x
test a b c x = refl
