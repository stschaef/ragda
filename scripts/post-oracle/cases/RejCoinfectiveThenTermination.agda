{-# OPTIONS --safe #-}
-- CoInfectiveImport at the import comes before the termination error.
module RejCoinfectiveThenTermination where

open import PostLow

f : Nat → Nat
f n = f n
