-- --guarded is infective (Options/Base.hs:979): importing a module that uses
-- it from one that does not is an [InfectiveImport] error.
module RejImportGuardedWithout where

open import LibGuarded
