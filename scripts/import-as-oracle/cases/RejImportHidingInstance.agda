-- test/Fail/Issue4373's shape: `hiding (t)` on an import that does not open
-- removes the only instance from scope, so instance search finds no
-- candidate ([InstanceNoCandidate]), although t is in the signature.
module RejImportHidingInstance where
import InstLib hiding (t)
postulate
  search : ⦃ x : InstLib.T ⦄ → Set
fail : Set
fail = search
