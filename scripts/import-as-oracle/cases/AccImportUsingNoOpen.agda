-- Without `open`, the directive is applied to the imported module's own
-- scope (`ConcreteToAbstract.hs:2676-2683`), not to an opening.  The name in
-- the `using` list is still there.
module AccImportUsingNoOpen where
import AsLib using (A; foo)
q : AsLib.A
q = AsLib.foo
