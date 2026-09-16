-- `bindModule privateAccessInserted`: the alias goes into the *private* name
-- space, so opening the module that made it does not re-export it.  A build
-- that used `PublicAccess` here accepts this file.
module RejAliasNotReexported where
module Inner where
  import AsLib as L
open Inner
q : Set
q = L.A
