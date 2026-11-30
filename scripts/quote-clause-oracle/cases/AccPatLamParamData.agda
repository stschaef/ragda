module AccPatLamParamData where

-- The index is a list: the data projections _∷_-0 and _∷_-1 are
-- projection-like, quoted with their two dropped parameters unknown.
open import ShowDef
data All {A : Set} (P : A → Set) : List A → Set where
  nil  : All P []
  cons : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)
h : {A : Set} (P : A → Set) (ys : List A) → All P ys → List A
h P ys = λ { nil → ys ; (cons p ps) → ys }
_ : defOf h ≡ "function (clause A@hrw:(sort (lit 0)) ∷ P@vrw:(pi vrw (var 0 []) _. (sort (lit 0))) ∷ ys@vrw:(def Agda.Builtin.List.List hrw:(def Agda.Primitive.lzero []) ∷ vrw:(var 1 []) ∷ []) ∷ [] | hrw:(var 2) ∷ vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con AccPatLamParamData.All.nil []) ∷ [] = (con Agda.Builtin.List.List.[] hrw:? ∷ hrw:? ∷ [])) ∷ (clause p@vrw:(var 1 vrw:(def Agda.Builtin.List._∷_-0 hrw:? ∷ vrw:? ∷ vrw:(var 0 []) ∷ []) ∷ []) ∷ ps@vrw:(def AccPatLamParamData.All hrw:(var 3 []) ∷ vrw:(var 2 []) ∷ vrw:(def Agda.Builtin.List._∷_-1 hrw:? ∷ vrw:? ∷ vrw:(var 1 []) ∷ []) ∷ []) ∷ [] | vrw:(con AccPatLamParamData.All.cons hrw:(dot (def Agda.Builtin.List._∷_-0 hrw:? ∷ vrw:? ∷ vrw:(var 2 []) ∷ [])) ∷ hrw:(dot (def Agda.Builtin.List._∷_-1 hrw:? ∷ vrw:? ∷ vrw:(var 2 []) ∷ [])) ∷ vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.List.List._∷_ hrw:? ∷ hrw:? ∷ vrw:(def Agda.Builtin.List._∷_-0 hrw:? ∷ vrw:? ∷ vrw:(var 2 []) ∷ []) ∷ vrw:(def Agda.Builtin.List._∷_-1 hrw:? ∷ vrw:? ∷ vrw:(var 2 []) ∷ []) ∷ [])) ∷ [] [])) ∷ []"
_ = refl
