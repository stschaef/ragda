module InlineFunction where

-- The twin of InlineConstructor: INLINE on a function, and on the
-- constructor of a record that allows copattern matching, prints nothing.
data Unit : Set where
  tt : Unit

f : Unit
f = tt

{-# INLINE f #-}
{-# NOINLINE f #-}

record R : Set where
  constructor mk
  eta-equality
  field x : Unit

{-# INLINE mk #-}
