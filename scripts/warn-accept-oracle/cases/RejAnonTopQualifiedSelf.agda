-- No module header: the top-level module is named after the file
-- (ConcreteToAbstract.hs:1531), but, as for a named one, that name is not in
-- scope inside it.
data D : Set where
  c : D

x : RejAnonTopQualifiedSelf.D
x = c
