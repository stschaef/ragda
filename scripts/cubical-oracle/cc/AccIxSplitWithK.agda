-- The control for `AccIxSplitCC.agda`: the same split, `--with-K`.
--
-- Both binaries exit 0.  So the refusal its twin meets is caused by
-- `--cubical-compatible` and by `coverage::split::compute_neighbourhoods`'
-- answer to `Coverage.hs:906`, and not by anything about splitting on an
-- indexed family as such -- which this port does, here, successfully.
--
-- Keeping this row PASSing is also what makes the pair readable: if this one
-- ever turns OVER-REJECT, the twin's OVER-REJECT stops meaning what its
-- comment says it means.
{-# OPTIONS --with-K #-}
module AccIxSplitWithK where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Fin : Nat → Set where
  fz : (n : Nat) → Fin (suc n)
  fs : (n : Nat) → Fin n → Fin (suc n)

pred : (n : Nat) → Fin n → Nat
pred .(suc n) (fz n)   = n
pred .(suc n) (fs n i) = n
