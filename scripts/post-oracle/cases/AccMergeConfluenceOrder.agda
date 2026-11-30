{-# OPTIONS --rewriting #-}
-- The same two imports the other way round: PostRwX is merged before
-- PostRwY is, and PostRwY's own options check nothing.
module AccMergeConfluenceOrder where

open import PostRwX
open import PostRwY
