module RejMetaLeak where

open import Agda.Builtin.Nat

-- whenAbstractFreezeMetasAfter: the type of an abstract definition may not
-- be solved from its body.
abstract
  n : _
  n = zero
