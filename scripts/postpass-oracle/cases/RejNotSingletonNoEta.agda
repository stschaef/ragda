module RejNotSingletonNoEta where

record U : Set where
  no-eta-equality

u : U
u = _
