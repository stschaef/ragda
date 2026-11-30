{-# OPTIONS --rewriting --local-confluence-check #-}
-- Confluent on its own (it does not import PostRwY).
module PostRwX where

open import PostRwH

postulate
  eqX : f z ≡ s
{-# REWRITE eqX #-}
