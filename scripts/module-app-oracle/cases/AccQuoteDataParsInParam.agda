-- getDefinition of a data type from inside its parameterised module:
-- instantiateDef has applied `A`, so `dataPars` is 1 (Quote.hs quoteDefn).
module AccQuoteDataParsInParam where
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
  t : np D ≡ 1
  t = refl
