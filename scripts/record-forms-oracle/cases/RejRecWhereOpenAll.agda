-- A plain `open M` with no `using` or `renaming` supplies no field
-- (recordWhereNames' fromImport: UseEverything with no renaming is mempty),
-- so fst is missing here even though M defines it.
module RejRecWhereOpenAll where

open import Agda.Builtin.Nat

record P : Set where
  field
    fst : Nat
    snd : Nat

module M where
  fst = 3

p₂ : P
p₂ = record where
  open M
  snd = 5
