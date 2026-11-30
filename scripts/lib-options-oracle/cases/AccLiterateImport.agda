-- An imported .lagda is illiterated like the top-level file
-- (parseFile -> parseLiterateFile); it used to be lexed as plain Agda.
module AccLiterateImport where
open import LitTex
import LitMd
t : true ≡ true
t = refl
