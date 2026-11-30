module RejQuoteMetasByCreation where
open import Agda.Primitive
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Unit

vArg : Term → Arg Term
vArg = arg (arg-info visible (modality relevant quantity-ω))

lmax : Term → Term → Term
lmax x y = def (quote _⊔_) (vArg x ∷ vArg y ∷ [])

lz ls0 : Term
lz = def (quote lzero) []
ls0 = def (quote lsuc) (vArg lz ∷ [])

level : Term
level = def (quote Level) []

newMeta : Type → TC Term
newMeta = checkType unknown

-- Two level metas, l1 created before l2, quoted back in a sort after
-- normalisation: levelMax orders the summands by Ord Term, i.e. by MetaId,
-- i.e. creation order.  The first summand is then pinned to lzero, and the
-- other one to lsuc lzero: that succeeds only if the first summand is the
-- meta named in `second` below.
first : Term → TC ⊤
first (agda-sort (set (def _ (arg _ m ∷ _)))) = unify m lz
first _ = typeError (strErr "not a two-summand level" ∷ [])

macro
  probe : Term → TC ⊤
  probe hole =
    bindTC (newMeta level) λ l1 →
    bindTC (newMeta level) λ l2 →
    bindTC (normalise (agda-sort (set (lmax l2 l1)))) λ s →
    bindTC (first s) λ _ →
    bindTC (unify l1 ls0) λ _ →
    unify hole (con (quote tt) [])

t : ⊤
t = probe
