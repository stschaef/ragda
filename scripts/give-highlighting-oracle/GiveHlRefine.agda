-- Refine at NonInteractive: literal when no `?` is appended (highlighted),
-- printed back when one is (not highlighted); an overloaded constructor
-- resolved by its type (`stDisambiguatedNames`, `constructorInfo`).
module GiveHlRefine where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Bool : Set where
  true false : Bool

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

data Wrap : Set where
  zero : Wrap
  just : Nat → Wrap

f : Nat → Nat
f n = {!!}

g : Maybe Nat
g = {!!}

w : Wrap
w = {!!}

b : Bool
b = {!!}
