#!/usr/bin/env perl
# select.pl <graph.tsv> <N>
# From modgraph.pl's graph: the library's own modules (root-index 0; the first
# N of them in graph order when N > 0) and the dependency modules they
# (transitively) import, in graph order.  Prints
#   INC<TAB><include dir of the first own module, relative to the lib root>
#   DEP<TAB>module        (root-index > 0, needed by the selection)
#   OWN<TAB>module        (root-index 0, selected)
# Iterative (no recursion).
use strict; use warnings;
my ($g, $n) = @ARGV; $n //= 0;
open my $f, '<:encoding(UTF-8)', $g or die "$g: $!";
binmode STDOUT, ':encoding(UTF-8)';
my (@order, %rel, %ri, %imp);
while (<$f>) {
  chomp; my @c = split /\t/, $_, -1;
  push @order, $c[1]; $rel{$c[1]} = $c[2]; $ri{$c[1]} = $c[3]; $imp{$c[1]} = [split ' ', $c[4]];
}
my @own = grep { $ri{$_} == 0 } @order;
@own = @own[0 .. $n - 1] if $n > 0 && $n < @own;
my %need; my @stack = @own;
while (@stack) { my $m = pop @stack; next if $need{$m}++; push @stack, grep { exists $ri{$_} } @{$imp{$m}}; }
my $first = $own[0];
(my $p = $first) =~ s{\.}{/}g;
my $r = $rel{$first}; my $ix = rindex($r, $p);
my $inc = $ix > 0 ? substr($r, 0, $ix) : '.'; $inc =~ s{/+$}{}; $inc = '.' if $inc eq '';
print "INC\t$inc\n";
for my $m (@order) { next unless $need{$m}; print(($ri{$m} == 0 ? "OWN" : "DEP"), "\t$m\n"); }
