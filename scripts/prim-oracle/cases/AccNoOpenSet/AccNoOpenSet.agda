module AccNoOpenSet where

-- The default path: no `open` at all, and `Set` still resolves through the
-- implicit `using (Set)`.  Guards against a fix that moves the sorts.
postulate A : Set
