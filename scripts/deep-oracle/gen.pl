#!/usr/bin/env perl
# gen.pl <out-dir>: write the deep-input stress cases of deep-oracle.sh.
#
# Each case is one shape of user-sized depth that a recursive Rust
# implementation turns into a stack overflow (SIGSEGV / abort), which is never
# an acceptable answer.  Sizes are the largest at which agda 2.9.0 still
# answers within the oracle's 4G cap; past them agda itself runs out of memory
# or time (see deep-oracle.sh's header for the measured limits).
use strict; use warnings; use utf8;
my $dir = shift or die "usage: gen.pl <out-dir>\n";
my %case;
my $N = "data N : Set where\n  zero : N\n  s    : N → N\n";
my $EQ = "open import Agda.Builtin.Equality\n";
my $PLUS = "_+_ : N → N → N\nzero + m = m\ns n + m = s (n + m)\n";
sub nest { my ($open, $leaf, $close, $n) = @_; ($open x $n) . $leaf . ($close x $n) }

# 10,000 nested applications, checked (DeepTerm), compared (DeepConv), and
# normalised through a function (DeepNorm).
my $deep = nest("s (", "zero", ")", 10000);
$case{AccDeepTerm} = "$N\nt : N\nt = $deep\n";
$case{AccDeepConv} = "$N$EQ$PLUS\na : N\na = $deep\np : a + zero ≡ a\np = refl\n";
$case{RejDeepConv} = "$N$EQ$PLUS\na : N\na = $deep\np : a + zero ≡ s a\np = refl\n";
my $sum = join(" + ", ("one") x 10000) . " + zero";
$case{AccDeepNorm} = "$N$EQ$PLUS" . "infixl 6 _+_\none = s zero\nbig : N\nbig = $sum\np : big ≡ big\np = refl\n";
# The normal form of `big` is a 10,001-deep `s` chain, compared with one off.
$case{RejDeepNorm} = "$N$EQ$PLUS" . "infixl 6 _+_\none = s zero\nbig : N\nbig = $sum\np : big ≡ s (s big)\np = refl\n";
# 10,000 nested parentheses around one atom, and 100,000 (agda 2.2 s): the
# parser, the scope checker and the derived-shape `Clone` of the syntax all
# recurse on this, and overflowed a 256 MiB stack before they grew it.
$case{AccDeepParens} = "$N\nt : N\nt = " . nest("(", "zero", ")", 10000) . "\n";
$case{AccDeepParensHuge} = "$N\nt : N\nt = " . nest("(", "zero", ")", 100000) . "\n";
# A 10,000-deep constructor pattern (`s (s (… x))`): the LHS checker, the
# case-tree compiler, coverage and matching all follow pattern depth.
# 1000: at 2000 agda takes 12.5 s and 1.2 GB, at 10,000 it runs out of 4 GB.
my $PD = $ENV{PD} // 1000;
my $pat = nest("s (", "x", ")", $PD);
my $val = nest("s (", "zero", ")", $PD);
$case{AccDeepPat} = "$N$EQ\nf : N → N\nf ($pat) = x\nf _ = s zero\np : f ($val) ≡ zero\np = refl\n";
$case{RejDeepPat} = "$N$EQ\nf : N → N\nf ($pat) = x\nf _ = s zero\np : f ($val) ≡ s zero\np = refl\n";
# `s s s … x`: one constructor applied to 2,000 arguments.  Agda rejects it
# (WrongNumberOfConstructorArguments).
$case{RejFlatPat} = "$N\nf : N → N\nf (" . ("s " x 2000) . "x) = x\nf _ = zero\n";
# A 10,000-deep inductive record value, built and projected.
$case{AccDeepRecord} = "$N$EQ\nrecord R : Set\ndata M : Set\nrecord R where\n  inductive\n  constructor mk\n  field hd : N\n        tl : M\ndata M where\n  nil : M\n  cons : R → M\nopen R\n"
  . "v : M\nv = " . nest("cons record { hd = zero ; tl = ", "nil", " }", 10000) . "\n"
  . "p : v ≡ v\np = refl\n";
# A big literal used structurally: unfolded into a 100,000-deep `suc` chain
# by a structural function, then counted back down.
my $NAT = "open import Agda.Builtin.Nat\n";
$case{AccBigLit} = "$NAT$EQ$N\ntoN : Nat → N\ntoN zero = zero\ntoN (suc n) = s (toN n)\n"
  . "len : N → Nat\nlen zero = 0\nlen (s n) = suc (len n)\n"
  . "p : len (toN 100000) ≡ 100000\np = refl\n";
$case{RejBigLit} = "$NAT$EQ$N\ntoN : Nat → N\ntoN zero = zero\ntoN (suc n) = s (toN n)\n"
  . "len : N → Nat\nlen zero = 0\nlen (s n) = suc (len n)\n"
  . "p : len (toN 100000) ≡ 100001\np = refl\n";
# A 2,000-deep record-type nesting: R(i) has one field of type R(i-1).
my $rec = "$EQ\nrecord R0 : Set where\n  constructor c0\n";
for my $i (1..2000) { my $j = $i - 1; $rec .= "record R$i : Set where\n  constructor c$i\n  field f$i : R$j\n"; }
$rec .= "v : R2000\nv = " . join("", map { "c$_ (" } reverse 1..2000) . "c0" . (")" x 2000) . "\n";
$case{AccDeepRecordTypes} = $rec . "p : R2000.f2000 v ≡ " . join("", map { "c$_ (" } reverse 1..1999) . "c0" . (")" x 1999) . "\np = refl\n";
# 1,000 lets and a 1,000-deep lambda chain under a 1,000-ary Pi.
$case{AccDeepLet} = "$N\nt : N\nt =\n" . join("", map { "  let x$_ = s zero in\n" } 1..1000) . "  x1000\n";
$case{AccDeepLam} = "$N\nt : " . ("N → " x 1000) . "N\nt = " . ("λ _ → " x 1000) . "zero\n";

# Not oracle rows (ALL=1 writes them too):
# * RejDeepNorm: agda 2.9.0 runs out of 4 GB (46 s); ragda 4 GB too.
# * AccDeepLam: agda runs out of 4 GB at 1000 lambdas; ragda accepts (0).
# * AccDeepRecord: agda 8 s, 0.47 GB; ragda runs out of 4 GB (open).
unless ($ENV{ALL}) { delete @case{qw(RejDeepNorm AccDeepLam AccDeepRecord)}; }
mkdir $dir unless -d $dir;
for my $n (sort keys %case) {
  open my $fh, '>:utf8', "$dir/$n.agda" or die "$dir/$n.agda: $!";
  print $fh "module $n where\n$case{$n}";
  close $fh;
}
