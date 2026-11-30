-- `open M using () renaming (fst to snd)` supplies snd, not fst: the
-- binding goes to the field the renaming names.
module RejRecWhereRenaming where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P : Set where
  constructor _,_
  field
    fst : Nat
    snd : Nat

module M where
  fst = 3

p₃ : P
p₃ = record where
  open M using () renaming (fst to snd)
  fst = 1

t₅ : p₃ ≡ (3 , 1)
t₅ = refl
