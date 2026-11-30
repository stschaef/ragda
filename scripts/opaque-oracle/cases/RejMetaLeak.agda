module RejMetaLeak where

open import Agda.Builtin.Nat

-- whenAbstractFreezeMetasAfter covers opaque signatures too.
opaque
  n : _
  n = zero
