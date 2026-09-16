module AccImportRenamingNoOpen where
import AsLib renaming (foo to foo')
q : AsLib.A
q = AsLib.foo'
