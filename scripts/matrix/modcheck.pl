#!/usr/bin/env perl
# modcheck.pl <checker-cmd> <graph.tsv> <workdir> <out.tsv> [<dropped.txt>]
# Check every own module (root-index 0 of graph.tsv, in graph order) one at a
# time with <checker-cmd> run in <workdir>/0 (AGDA_DIR=<workdir>/agda-dir must
# exist).  A module that imports a failed/dropped module is DROPPED-DEP (not
# run).  Modules listed in <dropped.txt> (one per line) are treated as failed
# up front.  Interfaces accumulate in _build, so reruns after a patch are
# incremental.  out.tsv: status<TAB>module<TAB>first error.
use strict; use warnings;
my ($cmd, $g, $wd, $out, $dropf) = @ARGV;
my (%bad, @order, %rel, %ri, %imp);
if ($dropf && open my $d, '<', $dropf) { while (<$d>) { chomp; s/\s.*//; $bad{$_} = 'listed' if length } }
open my $f, '<:encoding(UTF-8)', $g or die;
while (<$f>) { chomp; my @c = split /\t/, $_, -1; push @order, $c[1]; $rel{$c[1]} = $c[2]; $ri{$c[1]} = $c[3]; $imp{$c[1]} = [split ' ', $c[4]]; }
open my $o, '>:encoding(UTF-8)', $out or die;
$ENV{AGDA_DIR} = "$wd/agda-dir";
chdir "$wd/0" or die;
my ($ok, $fail, $dep) = (0, 0, 0);
for my $m (@order) {
  next unless $ri{$m} == 0;
  if ($bad{$m}) { print $o "DROPPED\t$m\t$bad{$m}\n"; next }
  my @b = grep { $bad{$_} } @{$imp{$m}};
  if (@b) { $bad{$m} = "imports $b[0]"; $dep++; print $o "DROPPED-DEP\t$m\timports $b[0]\n"; next }
  my $file = $rel{$m}; $file =~ s{^\./}{};
  my $res = `timeout 900 $cmd '$file' 2>&1`; my $rc = $? >> 8;
  if ($rc == 0) { $ok++; print $o "OK\t$m\t\n"; }
  else {
    $fail++;
    my ($e) = $res =~ /(error:.*?)(?:\n\n|\z)/s; $e //= (split /\n/, $res)[-1] // ''; $e =~ s/\s+/ /g;
    $bad{$m} = 'failed'; print $o "FAIL\t$m\t" . substr($e, 0, 400) . "\n";
  }
  $o->flush;
}
print "ok=$ok fail=$fail dropped-dep=$dep\n";
