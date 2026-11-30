#!/usr/bin/env perl
# rank.pl all.cones <tsv>... : classify each sampled module's first-fire and compute cone-weighted counts.
use strict; use warnings;
my $cones = shift;
my %cone;
open my $c, '<', $cones or die; while (<$c>) { chomp; my @f = split /\t/; $cone{$f[1]} = [split / /, ($f[3] // '')]; } close $c;
my @rules = (
  [qr/ShouldBeEmpty/, 'B-absurd-IsOne'],
  [qr/UnequalTerms/, 'TERMS-42'],
  [qr/--rewriting/, 'B-rewriting-flag'],
  [qr/--guarded/, 'B-guarded-flag'],
  [qr/generalisable variable used where nothing generalises/, 'B-generalise-unused-var'],
  [qr/coverage checker met a definition it cannot analyse/, 'B-coverage-incomplete'],
  [qr/primTransp has to compute/, 'B-primTransp-compute'],
  [qr/InstanceNoCandidate/, 'B-List-Level'],
  [qr/NotInScope\]/, 'B-lambda-pattern-binder'],
  [qr/UnequalTypes/, 'TYPES-42'],
  [qr/has no definition in the signature/, 'CASCADE-hole'],
  [qr/import cone with holes/, 'CLEAN-but-holey-cone'],
  [qr/but only because|could not be loaded/, 'CASCADE-scope'],
  [qr/^$/, 'ACCEPT'],
);
my (%ff, %cls);
for my $t (@ARGV) {
  open my $fh, '<:encoding(UTF-8)', $t or die;
  while (<$fh>) { chomp; my @f = split /\t/, $_, -1; my ($m, $msg) = ($f[0], $f[5] // '');
    my $k = 'OTHER'; for my $r (@rules) { if ($msg =~ $r->[0]) { $k = $r->[1]; last } }
    $cls{$m} = $k; }
  close $fh;
}
# manual attributions from the bisections (see the report)
my %manual = (
  'Cubical.Core.Primitives' => 'B-multiface-hcomp',          # TERMS-42 at hfill/fill (Hf8)
  'Cubical.Functions.Fixpoint' => 'B-Set_-vs-generalised-level', # SU4
  'Cubical.Foundations.Isomorphism' => 'B-Set_-vs-generalised-level', # IsI
  'Agda.Builtin.Cubical.HCompU' => 'B-multiface-hcomp',
);
$cls{$_} = $manual{$_} for grep { exists $cls{$_} } keys %manual;
$cls{'Agda.Builtin.Cubical.HCompU'} = 'B-multiface-hcomp';
my @sample = grep { $cls{$_} ne 'ACCEPT' } sort keys %cls;
my %firstfire; $firstfire{$cls{$_}}++ for keys %cls;
print "FIRST-FIRE (n=", scalar(keys %cls), ")\n";
print "  $firstfire{$_}\t$_\n" for sort { $firstfire{$b} <=> $firstfire{$a} } keys %firstfire;
# cone: blocker B stops S if S or something in S's cone has root class B.
# Every cubical/ccl module transitively imports Cubical.Core.Primitives -> Agda.Builtin.Cubical.Glue -> HCompU.
my %cw;
for my $s (@sample) {
  my %seen;
  for my $m ($s, @{$cone{$s} // []}, 'Agda.Builtin.Cubical.HCompU') {
    my $k = $cls{$m} // next; next unless $k =~ /^(B-|TYPES|TERMS)/;
    $seen{$k} = 1;
  }
  $seen{'B-lambda-pattern-binder'} = 1 if grep { $_ eq 'Cubical.Relation.Nullary.Properties' } @{$cone{$s} // []};
  $cw{$_}++ for keys %seen;
}
print "CONE-WEIGHTED (n=", scalar(@sample), " non-accepted sampled modules)\n";
print "  $cw{$_}\t$_\n" for sort { $cw{$b} <=> $cw{$a} } keys %cw;
print "CLASSES\n"; print "  $_\t$cls{$_}\n" for sort keys %cls;
