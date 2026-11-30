-- Generalisation prunes the meta solved by instance search for `_%_`'s
-- irrelevant instance argument (`.{{_ : NonZero o}}`); its replacement is
-- made at the meta's own (irrelevant) modality, as pruneMeta's
-- `enterClosure mv` does (Generalize.hs:591).  stdlib Data.Nat.DivMod
-- (`%-congˡ`) and a 292-module cone refused ("a generalised meta whose
-- earlier solution disagrees with its pruned form").
module AccPruneIrrMeta where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

data ⊥ : Set where

NZ : Nat → Set
NZ zero = ⊥
NZ (suc _) = ⊤

record NonZero (n : Nat) : Set where
  field nonZero : NZ n

instance
  nz-suc : ∀ {n} → NonZero (suc n)
  nz-suc = record { nonZero = tt }

_%_ : (m n : Nat) .{{_ : NonZero n}} → Nat
m % suc n = mod-helper 0 n m n

variable m n o : Nat

%-congˡ : .{{_ : NonZero o}} → m ≡ n → m % o ≡ n % o
%-congˡ refl = refl

%-self : .{{_ : NonZero o}} → o % o ≡ 0
%-self {o = suc o} = lemma o
  where
  postulate lemma : ∀ k → mod-helper 0 k (suc k) k ≡ 0

check : 7 % 3 ≡ 1
check = refl

use : 7 % 3 ≡ 7 % 3
use = %-congˡ {o = 3} {m = 7} {n = 7} refl
