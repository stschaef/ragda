-- The same, reached through an alias.
module AccImportAsUsingNoOpen where
import AsLib as L using (A; foo)
q : L.A
q = L.foo
