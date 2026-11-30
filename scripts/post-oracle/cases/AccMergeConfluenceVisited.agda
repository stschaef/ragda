{-# OPTIONS --rewriting #-}
-- PostRwX is merged into this world first, and PostRwW's world starts
-- with it visited (createInterfaceIsolated's setVisitedModules), so it is
-- not merged, nor checked, again there after PostRwY.
module AccMergeConfluenceVisited where

open import PostRwX
open import PostRwW
