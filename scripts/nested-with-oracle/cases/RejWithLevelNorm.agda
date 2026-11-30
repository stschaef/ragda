-- With-abstraction compares normal forms syntactically, and upstream's
-- normalise rebuilds a level canonically (Reduce.hs:1403, `levelMax m <$>
-- normalise' as`).  Unfolding `F` substitutes three closed levels into
-- `a ⊔ b ⊔ c`; the with-expression and its occurrence in the type of `p`
-- (through the unfolding of `name`) must come out as the same level.
-- 1lab Cat.Instances.FinSets.Omega.
module RejWithLevelNorm where
open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate
  G  : ∀ {ℓ} → Set ℓ → Nat
  no : 1 ≡ 1 → Nat

F : ∀ {a b c} → Set a → Set b → Set c → Nat
F A B C = G (A → B → C)

card : ∀ {ℓ} (A : Set ℓ) → Nat
card A = F A Nat A

name : Nat → Nat
name x with card Nat
... | zero  = 0
... | suc _ = 1

from : (x : Nat) → name x ≡ 1 → Nat
from x p with card Nat
... | zero  = no p
... | suc _ = 0

from' : (x : Nat) → name x ≡ 1 → Nat
from' x p with F Nat Nat Nat
... | zero  = no p
... | suc _ = 0

from'' : (x : Nat) → name x ≡ 1 → Nat
from'' x p with G (Nat → Nat → Nat)
... | zero  = no p
... | suc _ = 0
