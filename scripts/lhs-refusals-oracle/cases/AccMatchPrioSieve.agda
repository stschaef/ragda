module AccMatchPrioSieve where

-- test/Succeed/Issue8559's `Breaks`: while the clauses are being checked,
-- clause (3) must fire for `sift-id true` -- the hard `No` on `{false}`
-- (split earlier) beats the `DontKnow` on `ftrue` in clause (2) (split
-- later).  Ignoring priorities, the DontKnow wins and the refl fails.

data _≡_ {A : Set} (a : A) : A → Set where
    refl : a ≡ a

data Bool : Set where
    false true : Bool

data _≤_ : Bool → Bool → Set where
    false≤ : ∀ b → false ≤ b
    true≤ : true ≤ true

id : ∀ b → b ≤ b
id false = false≤ false
id true = true≤

record IsSieve (B : Bool → Set) : Set where
    field
        sift : ∀ {a b} → a ≤ b → B b → B a
        sift-id : ∀ a (x : B a) → x ≡ sift (id a) x

data F : Bool → Set where
    ffalse : F false
    ftrue : F true

Breaks : IsSieve F
Breaks .IsSieve.sift {false} {false} _ x = x
Breaks .IsSieve.sift {false} {true} _ ftrue = ffalse
Breaks .IsSieve.sift {true} {true} _ x = x
Breaks .IsSieve.sift-id false _ = refl
Breaks .IsSieve.sift-id true _ = refl
