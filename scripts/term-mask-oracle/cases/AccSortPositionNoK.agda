-- The mask list is *positional*, and indexing it from the wrong end is a
-- defect this project has already shipped once: positivity's parameter
-- environment was keyed by parameter number rather than by de Bruijn index,
-- which swapped the parameters of every multi-parameter type and let
-- `Fail/Issue690` pass.
--
-- `g`'s first argument has type `Set`.  A sort is not a `Def`, so it is
-- neither `Datatype` nor `Record`, and `--without-K` masks it — genuinely,
-- with no reduction that could rescue it (contrast `AccReducingFamilyNoK`).
-- The second argument is `D`, a data type, and is not masked.  The recursion
-- descends on the second.
--
-- So the mask list here must be `[True, False, …]`.  Reverse it, index it from
-- the end, or build it from `Definition::ty` after the module telescope has
-- been instantiated, and it becomes `[False, True, …]`: the descending
-- argument is masked, `c y` gives `Unknown`, and this terminating program is
-- rejected.  That is the whole content of the row.
{-# OPTIONS --without-K #-}
module AccSortPositionNoK where

data D : Set where
  nil : D
  c   : D → D

g : Set → D → D
g X nil   = nil
g X (c y) = g X y
