module RejSortMetaInPostulate where
-- An unsolved meta in a postulate's type and no function clause at all: the
-- post-pass termination walk meets the meta (agda reads it as no call), and
-- the module is rejected with [UnsolvedMetaVariables].
postulate
  A : Set
  P : A → _
