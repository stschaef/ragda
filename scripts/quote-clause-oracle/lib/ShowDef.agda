-- A total printer for reflected definitions, so that a row can compare
-- ragda's `getDefinition` answer with agda's **exactly**: the expected
-- string in each row is what agda 2.9.0 itself prints.
module ShowDef where

open import Agda.Builtin.Reflection public renaming (bindTC to _>>=_)
open import Agda.Builtin.Unit public
open import Agda.Builtin.Nat public
open import Agda.Builtin.List public
open import Agda.Builtin.String public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Char

infixr 5 _++_
_++_ : String → String → String
_++_ = primStringAppend

paren : String → String
paren s = "(" ++ s ++ ")"

showVis : Visibility → String
showVis visible   = "v"
showVis hidden    = "h"
showVis instance′ = "i"

showRel : Relevance → String
showRel relevant   = "r"
showRel irrelevant = "ir"

showQuant : Quantity → String
showQuant quantity-0 = "0"
showQuant quantity-ω = "w"

showInfo : ArgInfo → String
showInfo (arg-info v (modality r q)) = showVis v ++ showRel r ++ showQuant q

showLit : Literal → String
showLit (nat n)    = "nat " ++ primShowNat n
showLit (word64 n) = "word64"
showLit (float x)  = "float"
showLit (char c)   = "char " ++ primShowChar c
showLit (string s) = "string " ++ primShowString s
showLit (name x)   = "name " ++ primShowQName x
showLit (meta x)   = "meta"

mutual
  showTerm : Term → String
  showTerm (var x args)  = paren ("var " ++ primShowNat x ++ " " ++ showArgs args)
  showTerm (con c args)  = paren ("con " ++ primShowQName c ++ " " ++ showArgs args)
  showTerm (def f args)  = paren ("def " ++ primShowQName f ++ " " ++ showArgs args)
  showTerm (lam v (abs s t)) = paren ("lam " ++ showVis v ++ " " ++ s ++ ". " ++ showTerm t)
  showTerm (pat-lam cs args) = paren ("pat-lam " ++ showClauses cs ++ " " ++ showArgs args)
  showTerm (pi (arg i a) (abs s b)) =
    paren ("pi " ++ showInfo i ++ " " ++ showTerm a ++ " " ++ s ++ ". " ++ showTerm b)
  showTerm (agda-sort s) = paren ("sort " ++ showSort s)
  showTerm (lit l)       = paren ("lit " ++ showLit l)
  showTerm (meta x args) = "meta"
  showTerm unknown       = "?"

  showSort : Sort → String
  showSort (set t)     = paren ("set " ++ showTerm t)
  showSort (lit n)     = paren ("lit " ++ primShowNat n)
  showSort (prop t)    = paren ("prop " ++ showTerm t)
  showSort (propLit n) = paren ("propLit " ++ primShowNat n)
  showSort (inf n)     = paren ("inf " ++ primShowNat n)
  showSort unknown     = "?"

  showArgs : List (Arg Term) → String
  showArgs []                = "[]"
  showArgs (arg i t ∷ args)  = showInfo i ++ ":" ++ showTerm t ++ " ∷ " ++ showArgs args

  showPat : Pattern → String
  showPat (con c ps) = paren ("con " ++ primShowQName c ++ " " ++ showPats ps)
  showPat (dot t)    = paren ("dot " ++ showTerm t)
  showPat (var x)    = paren ("var " ++ primShowNat x)
  showPat (lit l)    = paren ("lit " ++ showLit l)
  showPat (proj f)   = paren ("proj " ++ primShowQName f)
  showPat (absurd x) = paren ("absurd " ++ primShowNat x)

  showPats : List (Arg Pattern) → String
  showPats []               = "[]"
  showPats (arg i p ∷ ps)   = showInfo i ++ ":" ++ showPat p ++ " ∷ " ++ showPats ps

  showTel : List (Σ String (λ _ → Arg Type)) → String
  showTel []                     = "[]"
  showTel ((s , arg i t) ∷ tel)  = s ++ "@" ++ showInfo i ++ ":" ++ showTerm t ++ " ∷ " ++ showTel tel

  showClause : Clause → String
  showClause (clause tel ps t)      = paren ("clause " ++ showTel tel ++ " | " ++ showPats ps ++ " = " ++ showTerm t)
  showClause (absurd-clause tel ps) = paren ("absurd-clause " ++ showTel tel ++ " | " ++ showPats ps)

  showClauses : List Clause → String
  showClauses []       = "[]"
  showClauses (c ∷ cs) = showClause c ++ " ∷ " ++ showClauses cs

showDef : Definition → String
showDef (function cs)        = "function " ++ showClauses cs
showDef (data-type pars cs)  = "data-type"
showDef (record-type c fs)   = "record-type"
showDef (data-cons d q)      = "data-cons"
showDef axiom                = "axiom"
showDef prim-fun             = "prim-fun"

macro
  defOf : Name → Term → TC ⊤
  defOf x hole = getDefinition x >>= λ d → unify hole (lit (string (showDef d)))
