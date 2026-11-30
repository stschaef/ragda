-- Under --no-unicode the goals print with ASCII glyphs (unicodeOrAsciiEffect,
-- Options/Base.hs:1149): -> for the arrow, forall for a dependent one.
-- Must-fail: printing in the Unicode mode whatever the option answers → and ∀.
{-# OPTIONS --no-unicode #-}
module NoUnicodeGoals where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

f : (Nat -> Nat) -> (P : Nat -> Set) -> P zero -> Set
f g P p = {!!}

h : Nat -> Nat
h = {!!}
