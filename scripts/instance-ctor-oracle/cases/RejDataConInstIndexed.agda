module RejDataConInstIndexed where

-- Twin of AccDataConInstIndexed: no instance fills `Z (suc zero)`.

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Z : Nat → Set where
  instance
    z : Z zero

need : (n : Nat) {{_ : Z n}} → Nat
need n = n

w : Nat
w = need (suc zero)
