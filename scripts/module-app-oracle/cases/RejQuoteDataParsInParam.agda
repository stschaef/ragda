-- Twin of AccQuoteDataParsInParam: quoting `dataPars` with the module
-- parameters subtracted twice gives 0, which agda 2.9.0 rejects.
module RejQuoteDataParsInParam where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List

macro
  np : Name → Term → TC ⊤
  np d hole = bindTC (getDefinition d) λ where
    (data-type n _) → unify hole (lit (nat n))
    _ → typeError []

module M (A : Set) where
  data D (x : A) : Set where
    c : D x
  t : np D ≡ 0
  t = refl
