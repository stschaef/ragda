module EtaCommon where

open import Agda.Builtin.Reflection public
open import Agda.Builtin.Bool public
open import Agda.Builtin.List public
open import Agda.Builtin.Unit public
open import Agda.Builtin.Equality public

record IsR {B : Set} (_+_ : B → B → B) : Set where
  field comm : (x y : B) → x + y ≡ y + x

record RStr (A : Set) : Set where
  field
    _+_ : A → A → A
    isR : IsR _+_

record BStr (A : Set) : Set where
  field
    _+_ : A → A → A
    isR : IsR _+_

-- Is the term `def BStr._+_ _`?  (CommRingSolver's `findRingNames` test.)
isPlus : Term → Bool
isPlus (def n _) = primQNameEquality n (quote BStr._+_)
isPlus _ = false

toTm : Bool → Term
toTm true = con (quote true) []
toTm false = con (quote false) []

macro
  -- Does `normalise t` have head `BStr._+_`?
  headIsPlus : Term → Term → TC ⊤
  headIsPlus t hole = bindTC (normalise t) λ v → unify hole (toTm (isPlus v))
