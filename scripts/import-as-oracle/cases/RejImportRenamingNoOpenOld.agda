-- ... and a renamed name is gone under its old spelling there as well.
module RejImportRenamingNoOpenOld where
import AsLib renaming (foo to foo')
q : AsLib.A
q = AsLib.foo
