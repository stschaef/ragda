module ConeSafeMidC where

-- Not `--safe`, and imported by a `--safe` module that is *itself* imported by
-- a module that is not.  `checkOptionsCompatible` is asked once per edge of
-- the import graph, so the violation is at the B/C edge; comparing everything
-- against the file on the command line would miss it, because that file is not
-- `--safe` either.
postulate A : Set
