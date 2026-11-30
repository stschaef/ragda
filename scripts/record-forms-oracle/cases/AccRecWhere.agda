-- `record where` (ConcreteToAbstract recordWhereNames, Rules/Term.hs
-- checkRecordWhere): fields defined in any order, one in terms of another,
-- a non-field helper, and fields from an `open` with `using` and `renaming`.
module AccRecWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P : Set where
  constructor _,_
  field
    fst : Nat
    snd : Nat

module M where
  fst = 3
  other = 9

p₁ : P
p₁ = record where
  snd = 7
  fst = snd + 3
  helper = 100

t₁ : p₁ ≡ (10 , 7)
t₁ = refl

p₂ : P
p₂ = record where
  open M using (fst)
  snd = 5

t₄ : p₂ ≡ (3 , 5)
t₄ = refl

p₃ : P
p₃ = record where
  open M using () renaming (fst to snd)
  fst = 1

t₅ : p₃ ≡ (1 , 3)
t₅ = refl
