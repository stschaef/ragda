-- The same through an alias: `import InstLib as I hiding (t)`.
module RejImportAsHidingInstance where
import InstLib as I hiding (t)
postulate
  search : ⦃ x : I.T ⦄ → Set
fail : Set
fail = search
