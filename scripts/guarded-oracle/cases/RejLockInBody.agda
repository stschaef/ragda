{-# OPTIONS --guarded #-}
-- A @tick domain written inside a definition body, not in a signature, with
-- primLockUniv unbound: checkDomain raises NoBindingForPrimitive
-- (Rules/Term.hs:340).  The signature-only domain_attributes audit does not
-- see it, so a build that honours --guarded without refusing or checking the
-- lock accepts this.
module RejLockInBody where

T : Set₁
T = (@tick x : Set) → Set
