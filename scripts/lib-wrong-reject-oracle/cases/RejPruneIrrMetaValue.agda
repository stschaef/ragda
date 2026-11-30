-- Twin of AccPruneIrrMeta: the generalised statement is false
-- (`m % o` against `suc n % o`).
module RejPruneIrrMetaValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

data ⊥ : Set where

NZ : Nat → Set
NZ zero = ⊥
NZ (suc _) = ⊤

record NonZero (n : Nat) : Set where
  field nonZero : NZ n

_%_ : (m n : Nat) .{{_ : NonZero n}} → Nat
m % suc n = mod-helper 0 n m n

variable m n o : Nat

%-bad : .{{_ : NonZero o}} → m ≡ n → m % o ≡ suc n % o
%-bad refl = refl
