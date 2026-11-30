#!/usr/bin/env perl
# drop.pl <graph.tsv> <report.tsv> <MIKAN-DROPPED.txt>...
# Mikan-variant sources: remove from the graph the modules listed in the
# MIKAN-DROPPED.txt files (module<TAB>reason, first token is the module) and
# every module that imports one, transitively (graph order is topological).
# Prints the filtered graph; report.tsv gets: module<TAB>direct|imports X<TAB>root-index.
use strict; use warnings;
my ($g, $rep, @df) = @ARGV;
my (%bad, %why);
for my $d (@df) { open my $f, '<:encoding(UTF-8)', $d or next;
  while (<$f>) { chomp; next if /^\s*(#|$)/; my ($m, $r) = split /\t/, $_, 2; $bad{$m} = 1; $why{$m} = 'listed' . (defined $r && length $r ? ": $r" : ''); } }
open my $f, '<:encoding(UTF-8)', $g or die; open my $r, '>:encoding(UTF-8)', $rep or die;
binmode STDOUT, ':encoding(UTF-8)';
while (<$f>) {
  my $line = $_; chomp; my @c = split /\t/, $_, -1;
  if (!$bad{$c[1]}) { my ($b) = grep { $bad{$_} } split ' ', $c[4]; if (defined $b) { $bad{$c[1]} = 1; $why{$c[1]} = "imports $b" } }
  if ($bad{$c[1]}) { print $r "$c[1]\t$why{$c[1]}\t$c[3]\n"; next }
  print $line;
}
