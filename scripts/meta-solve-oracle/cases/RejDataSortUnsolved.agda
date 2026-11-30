-- Nothing solves the sort meta of D: the CheckDataSort constraint (and the
-- meta) stay unsolved, which must reject.
module RejDataSortUnsolved where

data D : _ where
