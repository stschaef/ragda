-- Shared prelude for the `rewrite`-clause oracle.  Kept in one file per case
-- (spliced by `scripts/rewrite-oracle.sh`) because this port does not
-- typecheck imports yet, so a two-file test would measure the wrong thing.

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

-- The discriminator.  `w : T e` typechecks iff `e` reduced to `true`, and
-- `w : S e` iff it reduced to `false`.  This is what lets the oracle see
-- *which occurrence* a `rewrite` rewrote: rewriting the wrong occurrence can
-- still leave a well-typed goal, so a plain type error would not distinguish
-- the two.
T : Bool -> Set
T true  = Unit
T false = Empty

S : Bool -> Set
S true  = Empty
S false = Unit

not : Bool -> Bool
not true  = false
not false = true

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

{-# BUILTIN NATURAL Nat #-}

_+_ : Nat -> Nat -> Nat
zero  + n = n
suc m + n = suc (m + n)

infixl 6 _+_

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

{-# BUILTIN EQUALITY _==_ #-}

-- Without this, `_==_` takes Agda's default `infixl 20` and binds TIGHTER than
-- `_+_`, so `n + zero == n` parses as `n + (zero == n)`.
infix 4 _==_

sym : {A : Set} {x y : A} -> x == y -> y == x
sym refl = refl

-- A two-argument witness, so that a case can pin *which* of two occurrences a
-- rewrite touched.
data Pair (A B : Set) : Set where
  pair : A -> B -> Pair A B
