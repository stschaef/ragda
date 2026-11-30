module RejPatSynInstVisible where

-- An instance parameter of a pattern synonym must be bound in instance
-- position on the right (agda: IllegalInstanceVariableInPatternSynonym).
data D : Set where
  c : D → D

pattern p {{d}} = c d
