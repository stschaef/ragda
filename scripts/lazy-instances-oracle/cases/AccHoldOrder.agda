-- The three instance goals of `mk (emb (1 + k) f (get (2 + k)))` are flushed
-- when the application is done: `C ?A (2 + k)` first (its candidates all fit
-- while the literal `2` is unresolved, and are kept), then the `Number`
-- instances of `2` and of `1`.  Only with both solved does the type of
-- `get (2 + k)` meet `P (List Bool) (suc (1 + k))`, and then `c-nat` does not
-- fit.  findInstance' holds the other instance constraints while it checks
-- candidates (holdConstraints, InstanceArguments.hs:551), which keeps the
-- queue in that order.  Checked in another order, `C ?A (2 + k)` is retried
-- with `2` solved and `?A` still a meta, the overlap rules discard `c-gen`,
-- and `?A := List Nat` is committed.
module AccHoldOrder where

open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.FromNat

instance
  Number-Nat : Number Nat
  Number-Nat .Number.Constraint _ = ⊤
  Number-Nat .Number.fromNat n = n

record C (A : Set) (n : Nat) : Set where
  field dummy : ⊤

postulate
  instance
    c-gen : ∀ {A : Set} {n} → C (List A) (suc n)
    c-nat : ∀ {n} → C (List Nat) (suc n)
{-# OVERLAPPING c-nat #-}

P : Set → Nat → Set
P A zero          = A
P A (suc zero)    = A → A
P A (suc (suc n)) = A → A → P A n

postulate
  get : {A : Set} (n : Nat) ⦃ _ : C A n ⦄ → P A n
  emb : {A B : Set} (n : Nat) → (A → B) → P B (suc n) → P A (suc n)
  W   : Set → Nat → Set
  mk  : {A : Set} {n : Nat} → P A n → W A n
  f   : Bool → List Bool

inst : ∀ {k} → W Bool (suc (suc k))
inst {k} = mk (emb (1 + k) f (get (2 + k)))
