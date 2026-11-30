-- The same wrong accept, reached through an alias -- the shape the `as`
-- clause made newly reachable.
module RejImportAsUsingNoOpen where
import AsLib as L using (A; foo)
q : L.A
q = L.bar
