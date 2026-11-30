module RejRecUpdateHiddenUnsolved where
open import RecUpdateBase

-- An omitted hidden field is NOT copied from the old value
-- (Rules/Term.hs replaceFields: only visible fields are); it is a fresh
-- meta that nothing solves.
h' : H
h' = record h { m = 4 }
