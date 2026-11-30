{-# OPTIONS --rewriting #-}

-- No module header: the top-level module is named after the file
-- (ConcreteToAbstract.hs:1531), and that is how the ambiguous candidates are
-- printed.
data D : Set where c : D
data E : Set where c : E

{-# OVERLAPS c #-}
{-# REWRITE c #-}
