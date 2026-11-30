module AccNonTerminatingInMutual where

mutual
  {-# NON_TERMINATING #-}
  Foo : Set
  Foo = Foo
