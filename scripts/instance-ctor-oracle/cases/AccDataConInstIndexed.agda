module AccDataConInstIndexed where

-- An indexed data type: the instance constructor fills the index it
-- targets (cf. test/Succeed/Issue1377).

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Z : Nat → Set where
  instance
    z : Z zero

need : (n : Nat) {{_ : Z n}} → Nat
need n = n

w : Nat
w = need zero
