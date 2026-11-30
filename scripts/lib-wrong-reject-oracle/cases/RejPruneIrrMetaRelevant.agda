-- Twin of AccPruneIrrMeta: the replacement meta is irrelevant because the
-- instance argument is; the irrelevant instance variable still may not be
-- used where a relevant `NonZero o` is needed.
module RejPruneIrrMetaRelevant where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

data ⊥ : Set where

NZ : Nat → Set
NZ zero = ⊥
NZ (suc _) = ⊤

record NonZero (n : Nat) : Set where
  field nonZero : NZ n

_%′_ : (m n : Nat) {{_ : NonZero n}} → Nat
m %′ suc n = mod-helper 0 n m n

variable m n o : Nat

%-congˡ : .{{_ : NonZero o}} → m ≡ n → m %′ o ≡ n %′ o
%-congˡ refl = refl
