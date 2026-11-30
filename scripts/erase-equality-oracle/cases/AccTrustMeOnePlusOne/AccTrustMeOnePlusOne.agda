-- The endpoints are compared after normalisation: 1 + 1 and 2 are the same
-- normal form, so primTrustMe is refl and isRefl computes to true.
-- Byte-for-byte RejTrustMeZeroOne with the endpoints changed.
module AccTrustMeOnePlusOne where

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

test : T (isRefl (primTrustMe {x = 1 + 1} {y = 2}))
test = tt
