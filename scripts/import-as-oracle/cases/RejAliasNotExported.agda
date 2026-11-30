-- The alias must not conjure names the module does not export.
module RejAliasNotExported where
import AsLib as L
q : L.A
q = L.nope
