-- ... and the one that is not is gone -- from the *qualified* spelling, which
-- is the only spelling a non-opening import has.  Measured before the
-- `DontOpen` branch applied the directive at all: `agda` 42, this build 0.
-- A wrong accept, and the reason this pair is in the suite.
module RejImportUsingNoOpen where
import AsLib using (A; foo)
q : AsLib.A
q = AsLib.bar
