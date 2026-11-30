{-# OPTIONS --guarded #-}
-- A @tick lambda binder against a Pi type with no lock: upstream's
-- lambdaAnnotationCheck gives [WrongAnnotationInLambda].  Unlike the upstream
-- test, the lambda's argument is used, so nothing else objects.
module RejTickLambdaNoLockPi where

data B : Set where
  t : B

g : B → B
g = λ (@tick x) → x
