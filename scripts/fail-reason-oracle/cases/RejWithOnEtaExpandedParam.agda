module RejWithOnEtaExpandedParam where
-- tag: WithOnFreeVariable
-- Issue1342b: `wrap (wrapped x)` eta-contracts (etaContractRecord) to the
-- module parameter `x`.

data One : Set where
  one : One

record Wrap (A : Set) : Set where
  constructor wrap
  field wrapped : A
open Wrap

module M (x : Wrap One) where
  g : One
  g with wrap (wrapped x)
  g | _ = one
