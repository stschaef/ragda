module AccDefinitionBeforeDeclaration where

-- Issue #8435: the definitions come before their signatures in a mutual
-- block.  DefinitionBeforeDeclaration, benign.
mutual
  data D where
  data D : Set
  record R where
  record R : Set
