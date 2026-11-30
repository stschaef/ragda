-- Two aliases with the same name.  `~/agda/test/Fail/Issue481` is this shape
-- *with* module arguments as well, which is what sends it through
-- `checkModuleMacro` and `checkForModuleClash`; without them nothing checks
-- for a clash at all.
module AccAliasDuplicate where
import AsLib  as L
import AsLib2 as L
q : L.A
q = L.foo
