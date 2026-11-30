-- What a wrong grant actually costs, spelled out to the end.
--
-- `Bot` has one constructor and no base case, so it has no closed normal form
-- and `elim` turns an inhabitant of it into an inhabitant of *anything*.  Both
-- `elim` and `boom` are fine on their own — `elim` descends structurally and
-- `boom` does not recurse.  The single line that must be refused is
--
--     bad = wrap bad
--
-- and `wrap` is an inductive data constructor, which `constructor c ind args`
-- (`TermCheck.hs:860`) treats as *preserving* guardedness, never as creating
-- it.  Grant it and the file ends with a closed term of every type.
--
-- `--guardedness` is on, so the flag being read is not what saves this.
{-# OPTIONS --guardedness #-}
module RejBottomFromInductiveGuard where

data Bot : Set where
  wrap : Bot → Bot

bad : Bot
bad = wrap bad

elim : {A : Set} → Bot → A
elim (wrap e) = elim e

boom : {A : Set} → A
boom = elim bad
