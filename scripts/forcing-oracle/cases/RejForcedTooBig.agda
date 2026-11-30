-- fitsIn (Rules/Data.hs:1811) skips the sort check of a forced argument
-- only under --large-indices.  `A` is forced in `c`, and `A : Set` lives in
-- Set₁, which does not fit in `D : Set → Set`.  Skipping on forcedness
-- alone would accept this.
module RejForcedTooBig where

data D : Set → Set where
  c : (A : Set) → D A
