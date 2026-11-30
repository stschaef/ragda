-- The soundness pin: primTrustMe at 0 ≡ 1 must stay stuck.  If it reduced
-- to refl, isRefl would compute to true and `tt : ⊤` would check.
module RejTrustMeZeroOne where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.TrustMe

data ⊥ : Set where
record ⊤ : Set where constructor tt

T : Bool → Set
T true  = ⊤
T false = ⊥

isRefl : {x y : Nat} → x ≡ y → Bool
isRefl refl = true

test : T (isRefl (primTrustMe {x = 0} {y = 1}))
test = tt
