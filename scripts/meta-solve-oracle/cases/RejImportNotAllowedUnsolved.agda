-- The import left `X = _` open *without* --allow-unsolved-metas: agda
-- rejects the import, and with it this module.
module RejImportNotAllowedUnsolved where

import MetaSolveImports.NotAllowed
