-- Twin of AccUnusedArgSkipped: the negative occurrence is in `Phantom`'s
-- used argument, behind a definition that must be normalised to show it.
module RejUsedArgNormalised where

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

_^_ : (Set → Set) → Nat → Set → Set
(F ^ zero)  A = A
(F ^ suc n) A = F ((F ^ n) A)

Neg : Set → Set
Neg X = X → ⊥

data Phantom (A B : Set) : Set where
  mk : A → Phantom A B

data D : Set where
  c : Phantom ((Neg ^ suc zero) D) Nat → D
