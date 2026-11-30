{-# OPTIONS --rewriting --local-confluence-check #-}
module EC.A2 where

open import EC.C

postulate r2 : f 0 ≡ 1
{-# REWRITE r2 #-}
