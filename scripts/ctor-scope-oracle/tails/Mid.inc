-- `Mid`: the *second* of three constructors is the one whose type mentions a
-- constructor name, so there is a constructor after it to point forward at.
--
-- Every `Disc` clause here is `Unit`, deliberately.  `MidRefC` points forward
-- at `c`, and the only thing standing between it and exit 0 is the scope rule:
-- if an implementation bound all three names before checking any type,
-- `Disc c` would be `Unit`, `use = b unit` would typecheck, and the row would
-- read WRONG-ACCEPT rather than passing for an unrelated type error.

Disc a = Unit
Disc (b _) = Unit
Disc c = Unit

use : D
use = b unit
