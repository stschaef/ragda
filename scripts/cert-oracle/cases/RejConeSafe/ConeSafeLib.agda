module ConeSafeLib where

-- No `--safe`, so `checkOptionsCompatible` refuses the import below:
-- `--safe` is coinfective, and a `--safe` module may not be built out of one
-- that is not.
postulate A : Set
