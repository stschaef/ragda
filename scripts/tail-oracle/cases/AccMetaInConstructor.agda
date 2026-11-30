{-# OPTIONS --allow-unsolved-metas #-}
module AccMetaInConstructor where

interleaved mutual
  data Nat : Set
  data Fin : Nat → Set
  data _ where
    zero : Nat
  data _ where
    zero : Fin _
