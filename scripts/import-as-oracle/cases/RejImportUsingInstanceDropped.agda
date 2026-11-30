-- `using (T)` without open keeps only T: the instance t has no spelling.
module RejImportUsingInstanceDropped where
import InstLib using (T)
postulate
  search : ⦃ x : InstLib.T ⦄ → Set
fail : Set
fail = search
