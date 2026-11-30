-- `Last`: the *third* constructor is the one whose type mentions a
-- constructor name.  `Disc a = Unit` and `Disc b = Empty`, so `use = c unit`
-- typechecks exactly when that name resolved to `a`.

Disc a = Unit
Disc b = Empty
Disc (c _) = Unit

use : D
use = c unit
