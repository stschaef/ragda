-- `using` is a whitelist for the opening.
module RejOpenImportAsUsing where
open import AsLib as L using (A; foo)
q : A
q = bar
