module AccModTelDupF where

module A where
  postulate a : Set

module B (let module F = A) where
  b = F.a

module C (let module F = A) where
  c = F.a

d = B.b
e = C.c

module _ where
  postulate
    X Y : Set
    f : X → Y
    P : Y → Set
    x : X

  module M (x : X) where
    y = f x

  module _ (open M x) where
    postulate p : P y

  q : P (f x)
  q = p
