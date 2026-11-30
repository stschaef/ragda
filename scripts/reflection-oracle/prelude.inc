-- Shared prelude for `scripts/reflection-oracle.sh`.  Every row is a `≡` by
-- `refl` (or a `T`-style discriminator), so a reflected term that is *close
-- to* agda's but not equal to it is a rejection, not a silent accept.
--
-- The constructor aliases (`tcon`, `tvar`, ...) exist because `con`, `var`,
-- `lit` and `unknown` are each overloaded across `Term`, `Pattern` and
-- `Sort`; resolving an overloaded constructor against a still-blocked type is
-- a separate, unported postponement in this build, and the aliases keep the
-- rows about reflection rather than about that.

open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.String
open import Agda.Builtin.Char
open import Agda.Builtin.Maybe
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
open import Agda.Primitive

tcon : Name → List (Arg Term) → Term
tcon = con
tvar : Nat → List (Arg Term) → Term
tvar = var
tlit : Literal → Term
tlit = lit
slit : Nat → Sort
slit = lit
tunk : Term
tunk = unknown
vis hid : ArgInfo
vis = arg-info visible (modality relevant quantity-ω)
hid = arg-info hidden (modality relevant quantity-ω)

postulate a b : Set

record R : Set₁ where
  field
    fst : Set
    snd : Set

record P : Set where
  constructor _,,_
  field
    p1 : Nat
    p2 : Nat

module M (n : Nat) where
  f : Nat
  f = n

module N = M 3

pvar : Nat → Pattern
pvar = var
pcon : Name → List (Arg Pattern) → Pattern
pcon = con
tNat : Term
tNat = def (quote Nat) []
Tel : Set
Tel = List (Σ String (λ _ → Arg Type))
nTel : Tel
nTel = ("n" , arg vis tNat) ∷ []
noTel : Tel
noTel = []
natToNat : Term
natToNat = pi (arg vis tNat) (abs "n" tNat)
