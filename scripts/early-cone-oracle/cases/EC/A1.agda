{-# OPTIONS --rewriting --local-confluence-check #-}
module EC.A1 where

open import EC.C

postulate r1 : f 0 ≡ 0
{-# REWRITE r1 #-}
