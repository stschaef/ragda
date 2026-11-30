-- `Set : Set₁`, not `Set : Set`.  `Set` normally goes through `isNameOfUniv`
-- rather than its `PrimitiveSort` definition; this row and the three like it
-- check that neither road lets a sort be its own type.
module RejSetSelf where

bad : Set
bad = Set
