-- ... but the alias is bound to the whole module, so the hidden name is still
-- reachable through it.  The half a `hiding` applied to the wrong scope breaks.
module AccOpenImportAsHiddenQualified where
open import AsLib as L hiding (foo)
q : A
q = L.foo
