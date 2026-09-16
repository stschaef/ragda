-- `hiding` on a non-opening import hides from the qualified spelling too.
module RejImportHidingNoOpen where
import AsLib hiding (bar)
q : AsLib.A
q = AsLib.bar
