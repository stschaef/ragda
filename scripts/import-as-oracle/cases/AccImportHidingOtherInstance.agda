-- `hiding (other)` leaves the instance in scope.
module AccImportHidingOtherInstance where
import InstLib hiding (other)
postulate
  search : ⦃ x : InstLib.T ⦄ → Set
ok : Set
ok = search
