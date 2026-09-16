-- `Mid`: the *second* of three constructors is the one whose type mentions a
-- constructor name, so there is a constructor after it to point forward at.
--
-- Every `Disc` clause here is `Unit`, deliberately.  `MidRefC` points forward
-- at `c`, and the scope rule is the only thing standing between it and exit 0:
-- `Disc c` is `Unit` and `use = b unit` is well typed, so nothing else in the
-- file can reject the row and let it pass for the wrong reason.  (Measured:
-- under a build that bound all three names before checking any type, this row
-- does not reach exit 0 either -- it stops at exit 86, "the name MidRefC.D.c
-- is in scope but has no definition in the signature".  It is the `tag` column
-- in `expect.tsv`, not the exit code, that fails that build.)

Disc a = Unit
Disc (b _) = Unit
Disc c = Unit

use : D
use = b unit
