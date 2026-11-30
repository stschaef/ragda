module RejModTelMacroLeak where

module A where
  postulate a : Set

module B (let module F = A) where
  b = F.a

c = F.a
