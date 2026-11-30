{-# OPTIONS --rewriting #-}
-- mergeInterface checks PostRwX's rule under PostRwX's own
-- --local-confluence-check, against PostRwY's rule, which this module
-- merged first (Interaction/Imports.hs:354).  This module has no
-- confluence check of its own.
module RejMergeConfluenceSibling where

open import PostRwY
open import PostRwX
