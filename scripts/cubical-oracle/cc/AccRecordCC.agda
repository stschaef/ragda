-- `Rules/Record.hs:387` is a *generator*, and this case is what says so.
--
-- The one `cubicalCompatibleOption` reader in upstream's `Rules/Record.hs` is
--
--     whenM cubicalCompatibleOption do
--       escapeContext impossible npars do
--         addCompositionForRecord name haveEta con tel (map' argFromDom fs) ftel rect
--
-- and `Rules/Record/Cubical.hs`'s `addCompositionForRecord` raises no error at
-- all: it fills `recComp`/`conComp`, and `defineCompKitR` returns
-- `emptyCompKit` outright when the interval builtins are not bound.  So a
-- record definition cannot be rejected *by this site*, and this port does not
-- build the kit.
--
-- "We did not build it" is only safe if nothing looks, and nothing may look
-- *quietly*.  What this case checks is the other half: that discharging the
-- site by not building has not been confused with discharging it by refusing.
-- A build that refused every record under `--cubical-compatible` would be
-- sound and would fail here, which is exactly the confusion the suite has to
-- be able to see.
{-# OPTIONS --cubical-compatible #-}
module AccRecordCC where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Pair (A : Set) (B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

-- Eta-equality is on by default, so this is the branch of
-- `addCompositionForRecord` that calls `defineCompKitR` -- the one with the
-- most to generate and the most to go wrong.
record Wrap : Set where
  field
    unwrap : Pair Nat Nat
