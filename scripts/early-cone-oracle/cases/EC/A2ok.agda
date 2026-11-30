{-# OPTIONS --rewriting --local-confluence-check #-}
module EC.A2ok where

open import EC.C

postulate r2 : f 0 ≡ 0
{-# REWRITE r2 #-}
