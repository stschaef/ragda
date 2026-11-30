module RejUnmarkedSecondMutual where

mutual
  {-# NON_TERMINATING #-}
  Foo : Set
  Foo = Foo

mutual
  Bar : Set
  Bar = Bar
