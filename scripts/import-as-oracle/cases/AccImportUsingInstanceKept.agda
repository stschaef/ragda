-- `using (T; t)` keeps the instance in scope as InstLib.t.
module AccImportUsingInstanceKept where
import InstLib using (T; t)
postulate
  search : ⦃ x : InstLib.T ⦄ → Set
ok : Set
ok = search
