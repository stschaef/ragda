-- The alias reaches the imported module's submodules, which is the shape
-- `Agda/Builtin/Cubical/Equiv.agda` needs (`HCompU.Helpers`).
module AccAliasSubmodule where
import AsLib as L
q : L.A
q = L.Inner.baz
