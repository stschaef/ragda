#!/usr/bin/env perl
# leaves.pl all.cones scope-fail.tsv : scope-failing modules with no scope-failing module in their cone
use strict; use warnings;
my ($cones, $sf) = @ARGV;
my %cone;
open my $c, '<', $cones or die; while (<$c>) { chomp; my @f = split /\t/; $cone{$f[1]} = [split / /, ($f[3] // '')]; } close $c;
my %fail;
open my $s, '<', $sf or die; while (<$s>) { chomp; my ($m, $r) = split /\t/; $fail{$m} = $r; } close $s;
for my $m (sort keys %fail) {
  my @up = grep { $fail{$_} } @{$cone{$m} // []};
  print "LEAF\t$m\t$fail{$m}\n" unless @up;
}
# how many failing modules have each leaf in their cone
my %w;
for my $m (keys %fail) { for my $l (grep { $fail{$_} } (@{$cone{$m} // []})) { $w{$l}++ } }
for my $l (sort { $w{$b} <=> $w{$a} } keys %w) { print "W\t$l\t$w{$l}\n" }
