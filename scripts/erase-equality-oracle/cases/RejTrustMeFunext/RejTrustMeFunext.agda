-- `λ n → n + 0` and `λ n → n` are extensionally but not definitionally
-- equal (_+_ recurses on its first argument), so their normal forms differ
-- and primTrustMe stays stuck.  A check by extensional reasoning, or one that
-- ignored lambda bodies, would accept.
module RejTrustMeFunext where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.TrustMe

data ⊥ : Set where
record ⊤ : Set where constructor tt

T : Bool → Set
T true  = ⊤
T false = ⊥

isRefl : {A : Set} {x y : A} → x ≡ y → Bool
isRefl refl = true

test : T (isRefl (primTrustMe {x = λ (n : Nat) → n + 0} {y = λ n → n}))
test = tt
