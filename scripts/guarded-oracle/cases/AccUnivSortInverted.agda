-- Twin of RejUnivSortNotInverted without --guarded: univSortEquals inverts
-- `univSort ?s = Set₁` to `?s := Set` (Conversion.hs:1997), so this is solved.
module AccUnivSortInverted where

BEGIN = Set₁
END   = Set

mutual-block : BEGIN

L : Set₁
L = _

id : (A : L) → A → A
id A x = x

mutual-block = END
