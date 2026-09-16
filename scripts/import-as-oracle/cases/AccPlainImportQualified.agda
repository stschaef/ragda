-- The regression guard for the no-as-clause branch: `bindQModule` still runs.
module AccPlainImportQualified where
import AsLib
q : AsLib.A
q = AsLib.foo
