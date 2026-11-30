module RejSingletonDeepRefl where
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool

-- RejSingletonDeepRefl records nested 100 deep.
record ⊤′ : Set where

record R0 : Set where
  field u : Bool

record R1 : Set where
  field f1 : R0

record R2 : Set where
  field f2 : R1

record R3 : Set where
  field f3 : R2

record R4 : Set where
  field f4 : R3

record R5 : Set where
  field f5 : R4

record R6 : Set where
  field f6 : R5

record R7 : Set where
  field f7 : R6

record R8 : Set where
  field f8 : R7

record R9 : Set where
  field f9 : R8

record R10 : Set where
  field f10 : R9

record R11 : Set where
  field f11 : R10

record R12 : Set where
  field f12 : R11

record R13 : Set where
  field f13 : R12

record R14 : Set where
  field f14 : R13

record R15 : Set where
  field f15 : R14

record R16 : Set where
  field f16 : R15

record R17 : Set where
  field f17 : R16

record R18 : Set where
  field f18 : R17

record R19 : Set where
  field f19 : R18

record R20 : Set where
  field f20 : R19

record R21 : Set where
  field f21 : R20

record R22 : Set where
  field f22 : R21

record R23 : Set where
  field f23 : R22

record R24 : Set where
  field f24 : R23

record R25 : Set where
  field f25 : R24

record R26 : Set where
  field f26 : R25

record R27 : Set where
  field f27 : R26

record R28 : Set where
  field f28 : R27

record R29 : Set where
  field f29 : R28

record R30 : Set where
  field f30 : R29

record R31 : Set where
  field f31 : R30

record R32 : Set where
  field f32 : R31

record R33 : Set where
  field f33 : R32

record R34 : Set where
  field f34 : R33

record R35 : Set where
  field f35 : R34

record R36 : Set where
  field f36 : R35

record R37 : Set where
  field f37 : R36

record R38 : Set where
  field f38 : R37

record R39 : Set where
  field f39 : R38

record R40 : Set where
  field f40 : R39

record R41 : Set where
  field f41 : R40

record R42 : Set where
  field f42 : R41

record R43 : Set where
  field f43 : R42

record R44 : Set where
  field f44 : R43

record R45 : Set where
  field f45 : R44

record R46 : Set where
  field f46 : R45

record R47 : Set where
  field f47 : R46

record R48 : Set where
  field f48 : R47

record R49 : Set where
  field f49 : R48

record R50 : Set where
  field f50 : R49

record R51 : Set where
  field f51 : R50

record R52 : Set where
  field f52 : R51

record R53 : Set where
  field f53 : R52

record R54 : Set where
  field f54 : R53

record R55 : Set where
  field f55 : R54

record R56 : Set where
  field f56 : R55

record R57 : Set where
  field f57 : R56

record R58 : Set where
  field f58 : R57

record R59 : Set where
  field f59 : R58

record R60 : Set where
  field f60 : R59

record R61 : Set where
  field f61 : R60

record R62 : Set where
  field f62 : R61

record R63 : Set where
  field f63 : R62

record R64 : Set where
  field f64 : R63

record R65 : Set where
  field f65 : R64

record R66 : Set where
  field f66 : R65

record R67 : Set where
  field f67 : R66

record R68 : Set where
  field f68 : R67

record R69 : Set where
  field f69 : R68

record R70 : Set where
  field f70 : R69

record R71 : Set where
  field f71 : R70

record R72 : Set where
  field f72 : R71

record R73 : Set where
  field f73 : R72

record R74 : Set where
  field f74 : R73

record R75 : Set where
  field f75 : R74

record R76 : Set where
  field f76 : R75

record R77 : Set where
  field f77 : R76

record R78 : Set where
  field f78 : R77

record R79 : Set where
  field f79 : R78

record R80 : Set where
  field f80 : R79

record R81 : Set where
  field f81 : R80

record R82 : Set where
  field f82 : R81

record R83 : Set where
  field f83 : R82

record R84 : Set where
  field f84 : R83

record R85 : Set where
  field f85 : R84

record R86 : Set where
  field f86 : R85

record R87 : Set where
  field f87 : R86

record R88 : Set where
  field f88 : R87

record R89 : Set where
  field f89 : R88

record R90 : Set where
  field f90 : R89

record R91 : Set where
  field f91 : R90

record R92 : Set where
  field f92 : R91

record R93 : Set where
  field f93 : R92

record R94 : Set where
  field f94 : R93

record R95 : Set where
  field f95 : R94

record R96 : Set where
  field f96 : R95

record R97 : Set where
  field f97 : R96

record R98 : Set where
  field f98 : R97

record R99 : Set where
  field f99 : R98

record R100 : Set where
  field f100 : R99

t : (a b : R100) → a ≡ b
t a b = refl
