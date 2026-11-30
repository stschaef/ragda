-- Succeed/Issue3730: the import was checked under --allow-unsolved-metas and
-- left `X = _` open.  `checkSolvedMetas` runs per module, under that
-- module's options, so the importer (without the flag) is not charged.
module AccImportAllowedUnsolved where

import MetaSolveImports.Allowed
