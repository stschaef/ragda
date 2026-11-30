module RejImportWithArgsNoFile where
-- tag: FileNotFound
-- Issue481NonExistentModule: the import fails before the application runs,
-- so the error is FileNotFound and not NoSuchModule on the fresh name.

postulate A : Set

open import FrThereIsNoSuchModule A
