{-# OPTIONS --safe #-}
module RejSafeTerminating where

postulate A : Set

{-# TERMINATING #-}
f : A → A
f = f
