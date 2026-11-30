module InstOptDepQ where

postulate
  K : Set
  instance k : K
  useK : {{_ : K}} -> Set
