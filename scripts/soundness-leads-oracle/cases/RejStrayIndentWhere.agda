module RejStrayIndentWhere where
postulate A : Set
f : A → A
f x = y where
  y : A
  y = x
 g : A
h : Set
h = Set
