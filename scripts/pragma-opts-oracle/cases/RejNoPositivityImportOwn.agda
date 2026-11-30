module RejNoPositivityImportOwn where
open import HelperNoPos
data E : Set where
  lam : (E → E) → E
