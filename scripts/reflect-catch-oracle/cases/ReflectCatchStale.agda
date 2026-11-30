-- Helper (not a row): a Meta literal of this module, stale for an importer.
module ReflectCatchStale where
open import ReflectCatchBase

macro
  metaLit : Term → TC ⊤
  metaLit hole =
    checkType unknown (def (quote Nat) []) >>= λ
    { (meta m args) → unify hole (lit (meta m)) >> unify (meta m args) (lit (nat 42))
    ; _ → typeError [] }

staleMeta : Meta
staleMeta = metaLit
