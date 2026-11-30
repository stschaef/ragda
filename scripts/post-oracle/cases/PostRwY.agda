{-# OPTIONS --rewriting #-}
-- No confluence check of its own: its rule is checked by nobody.
module PostRwY where

open import PostRwH

postulate
  eqY : f z ≡ z
{-# REWRITE eqY #-}
