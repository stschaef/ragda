module ReflKit where
open import Agda.Builtin.Reflection public
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Unit public
open import Agda.Builtin.List public
open import Agda.Builtin.Sigma public

pis : Term → Nat
pis (pi _ (abs _ b)) = suc (pis b)
pis _ = 0

len : {A : Set} → List A → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)

nargs : Term → Nat
nargs (def _ as) = len as
nargs (con _ as) = len as
nargs (var _ as) = len as
nargs _ = 99

macro
  arityT : Name → Term → TC ⊤
  arityT d hole = bindTC (getType d) λ t → unify hole (lit (nat (pis t)))

  npars : Name → Term → TC ⊤
  npars d hole = bindTC (getDefinition d) λ where
    (data-type n _) → unify hole (lit (nat n))
    _ → unify hole (lit (nat 77))

  nfields : Name → Term → TC ⊤
  nfields d hole = bindTC (getDefinition d) λ where
    (record-type _ fs) → unify hole (lit (nat (len fs)))
    _ → unify hole (lit (nat 77))

  nargsOf : Term → Term → TC ⊤
  nargsOf t hole = unify hole (lit (nat (nargs t)))

  nclauses : Name → Term → TC ⊤
  nclauses d hole = bindTC (getDefinition d) λ where
    (function cs) → unify hole (lit (nat (len cs)))
    _ → unify hole (lit (nat 77))

  -- number of patterns in the first clause
  npats : Name → Term → TC ⊤
  npats d hole = bindTC (getDefinition d) λ where
    (function (clause _ ps _ ∷ _)) → unify hole (lit (nat (len ps)))
    (function (absurd-clause _ ps ∷ _)) → unify hole (lit (nat (len ps)))
    _ → unify hole (lit (nat 77))

  -- number of entries in the first clause's telescope
  ntel : Name → Term → TC ⊤
  ntel d hole = bindTC (getDefinition d) λ where
    (function (clause tel _ _ ∷ _)) → unify hole (lit (nat (len tel)))
    _ → unify hole (lit (nat 77))
