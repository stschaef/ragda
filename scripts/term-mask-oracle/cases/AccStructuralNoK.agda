-- Ordinary structural recursion on a `data` argument under `--without-K`.
--
-- A port that masked *everything* under `--without-K` — the lazy way to be
-- sound — passes every `Rej` case in this suite and fails here.  That is why
-- this row exists: it is the only thing separating "the masks are computed"
-- from "the masks are all `True`".
{-# OPTIONS --without-K #-}
module AccStructuralNoK where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data List : Set where
  []  : List
  _∷_ : Nat → List → List

length : List → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)
