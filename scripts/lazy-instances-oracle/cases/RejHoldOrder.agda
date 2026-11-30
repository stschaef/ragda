-- AccHoldOrder without the index on `C`: nothing keeps the first attempt on
-- `C ?A` from applying the overlap rules, `c-gen` is discarded while `?A` is
-- a meta, and `c-nat` (the only candidate left) commits `?A := List Nat`.
module RejHoldOrder where

open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.FromNat

instance
  Number-Nat : Number Nat
  Number-Nat .Number.Constraint _ = ⊤
  Number-Nat .Number.fromNat n = n

record C (A : Set) : Set where
  field dummy : ⊤

postulate
  instance
    c-gen : ∀ {A : Set} → C (List A)
    c-nat : C (List Nat)
{-# OVERLAPPING c-nat #-}

P : Set → Nat → Set
P A zero          = A
P A (suc zero)    = A → A
P A (suc (suc n)) = A → A → P A n

postulate
  get : {A : Set} (n : Nat) ⦃ _ : C A ⦄ → P A n
  emb : {A B : Set} (n : Nat) → (A → B) → P B (suc n) → P A (suc n)
  W   : Set → Nat → Set
  mk  : {A : Set} {n : Nat} → P A n → W A n
  f   : Bool → List Bool

inst : ∀ {k} → W Bool (suc (suc k))
inst {k} = mk (emb (1 + k) f (get (2 + k)))
