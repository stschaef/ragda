module Main where

-- Nothing but the import, so this module's verdict is L's (see `standalone`).
-- L's abstract block unfolds its own definitions (Cubical.Structures.Pointed's
-- `pointed-sip⁻-refl`, cut down).  Checked as the main module, L is under its
-- own `Section`, i.e. `withCurrentModule L`; checked as an import it went
-- through the cone's declaration walk, which gave it no current module, so
-- `isAccessibleDef` hid L's own abstract bodies from L: exit 0 alone, 86
-- here.  Cold, write and warm all agreed on the 86, so only the `standalone`
-- comparison sees it.
import L
