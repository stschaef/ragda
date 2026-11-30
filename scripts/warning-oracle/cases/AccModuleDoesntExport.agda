module AccModuleDoesntExport where

-- ModuleDoesntExport, UselessHiding and DuplicateUsing: benign, and the
-- offending names are dropped from the directive.
module A where
  postulate C : Set
  module E where

open A using (B; C; C; module P) renaming (D to C')
open A using (C) hiding (Z)
