module RejModuleBodyOpenLeak where

module Star where
  S : Set₁
  S = Set

module A where
  open Star
  T : Set₁
  T = S

postulate z : S
