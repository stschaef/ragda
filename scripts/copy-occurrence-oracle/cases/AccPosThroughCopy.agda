-- stdlib Data.Trie.NonEmpty in miniature: Trie occurs (guarded) in the
-- argument of a datatype reached through a module application, inside a
-- mutual function body, which the analysis does not normalise.
module AccPosThroughCopy where

module Trees (Key : Set) where
  data Tree (A : Key → Set) : Set where
    leaf : Tree A
    node : (k : Key) → A k → Tree A → Tree A

module Tries (Key : Set) where
  module T = Trees Key

  data Trie : Set
  Tries : Set

  data Trie where
    node : Tries → Trie

  Tries = T.Tree (λ _ → Trie)
