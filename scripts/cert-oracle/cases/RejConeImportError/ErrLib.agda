module ErrLib where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Bool : Set where
  true false : Bool

-- A genuine type error, and the first hole of the importer's cone: agda
-- stops at `import ErrLib` with it.
oops : Nat
oops = true

ok : Nat
ok = zero
