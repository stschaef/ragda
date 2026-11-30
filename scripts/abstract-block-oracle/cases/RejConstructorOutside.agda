module RejConstructorOutside where

abstract
  data B : Set where
    x : B

-- AbstractConstructorNotInScope (Issue3744's shape).
y : B
y = x
