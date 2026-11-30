#!/usr/bin/env perl
# rank.pl <out-of-scope.tsv> <census metrics.tsv>
#
# The metrics file is scripts/sweep-parallel.sh's census=1 output:
#   exit<TAB>basename<TAB>cpu<TAB>rss<TAB>wall<TAB>why
# where `why` is the full first `unimplemented: ...` line (exit 86) or
# `error [Tag]` (exit 42).  Cases listed as `Succeed<TAB>stem` in the scope
# file are dropped.  Each refusal message is NORMALISED, not truncated to a
# fixed head (the census tail trap): file positions, numbers, option words,
# backquoted / quoted names and module names in the known variable slots are
# replaced by placeholders, and the per-run "; the N imported module(s) ..."
# tail is removed.  Same approach as scripts/cubical-census/firstfire.pl.
use strict; use warnings; binmode STDOUT, ":encoding(UTF-8)";
my ($scope, $metrics) = @ARGV;
my %out;
open my $s, '<', $scope or die "$scope: $!";
while (<$s>) { chomp; my ($suite, $n) = split /\t/; $out{$n} = 1 if $suite eq 'Succeed'; }
close $s;
# Succeed cases the reference agda 2.9.0 binary rejects as well (category
# `both-reject` in scripts/perf/known-version-skew.txt): parity, listed apart
# from the wrong rejects.
my %both;
(my $known = $0) =~ s{refusal-census/rank\.pl$}{perf/known-version-skew.txt};
if (open my $k, '<', $known) {
  while (<$k>) {
    chomp; next if /^#/ || $_ eq ''; my ($c, $cat, $ev) = split /\t/;
    if (($cat // '') eq 'both-reject') { (my $st = $c) =~ s/\..*$//; $both{$st} = $ev; }
  }
  close $k;
}

sub norm {
  my $m = shift // '';
  $m =~ s/^ragda: //; $m =~ s/^unimplemented: //; $m =~ s/^typecheck: //;
  # Imported-module refusals: the importing module's own reason is the
  # imported module's; keep that reason, name the slot.
  $m =~ s/^this module's own post-passes are all discharged, but the imported module \S+ is not certifiable by this build: /IMPORT NOT CERTIFIABLE: /;
  $m =~ s/; the \d+ imported module.*$//;
  $m =~ s/; \d+ metavariable\(s\) still open.*$//;
  $m =~ s/\s*\(agda_tc::[^)]*\)//g;
  $m =~ s/ is not implemented\b//;
  $m =~ s/in an OPTIONS pragma at \S+/in an OPTIONS pragma at _/g;
  $m =~ s/ at \/\S+:[\d.\-]+/ at _/g;
  $m =~ s/\/home\/\S+/_PATH_/g;
  $m =~ s/reached neither the option record nor the unhonoured list.*$/reached neither the option record nor the unhonoured list: _/;
  # GenericError bodies: the names inside are the variable part.
  $m =~ s/(Missing field|variable|The record type|Duplicate field in record:|have the field) \S+/$1 _/g;
  $m =~ s/reported (\w+)\("([^"]{0,40})[^"]*"\)/reported $1("$2...")/;
  # UnsolvedConstraints{<set>}: one bucket; the constraint set is the tail.
  $m =~ s/reported UnsolvedConstraints\{[^}]*\}/reported UnsolvedConstraints{...}/;
  $m =~ s/`[^`]*`/`_`/g;
  $m =~ s/\b\d+\b/N/g;
  $m =~ s/\s+/ /g; $m =~ s/^ //; $m =~ s/ $//;
  return substr($m, 0, 240);
}

my (%ff, %rows, %exits, @wrong, @parity, @other);
# The UnsolvedConstraints bucket, split.  agda-cli's message carries the
# stuck set as sorted, deduplicated `Kind/Blocker` pairs (typecheck.rs
# stuck_shapes); norm() folds them into one bucket, so they are re-read here
# from the raw message.  %uc_set: by the whole set of pairs; %uc_kind: by
# the set of constraint kinds alone (blockers dropped).
my (%uc_set, %uc_kind, %uc_rows);
open my $t, '<:encoding(UTF-8)', $metrics or die "$metrics: $!";
my ($n, $skipped) = (0, 0);
while (<$t>) {
  chomp; my @f = split /\t/, $_, -1;
  my ($ec, $b, $why) = @f[0, 1, 5];
  (my $stem = $b) =~ s/\..*$//;
  if ($out{$stem}) { $skipped++; next; }
  $n++; $exits{$ec}++;
  next if $ec eq '0';
  if ($ec eq '86') {
    my $k = norm($why); $ff{$k}++; push @{$rows{$k}}, $stem;
    if ($why =~ /reported UnsolvedConstraints\{([^}]*)\}/) {
      my $set = $1; $set = '(empty)' if $set eq '';
      $uc_set{$set}++; push @{$uc_rows{$set}}, $stem;
      my %kinds; $kinds{(split m{/}, $_)[0]} = 1 for split /, /, $set;
      $uc_kind{join(', ', sort keys %kinds)}++;
    }
  }
  elsif ($ec eq '42' && exists $both{$stem}) { push @parity, "$stem\t$why\t$both{$stem}"; }
  elsif ($ec eq '42') { push @wrong, "$stem\t$why"; }
  else { push @other, "$stem\texit $ec"; }
}
close $t;
print "Succeed census, in scope: $n cases ($skipped out of scope dropped)\n";
print "EXITS\n"; printf "  exit %-4s %5d\n", $_, $exits{$_} for sort { $a <=> $b } keys %exits;
print "\nFIRST-FIRE (exit 86, normalised first refusal message; count, reason)\n";
for my $k (sort { $ff{$b} <=> $ff{$a} || $a cmp $b } keys %ff) { printf "  %4d  %s\n", $ff{$k}, $k; }
my $ucn = 0; $ucn += $_ for values %uc_set;
print "\nUNSOLVED-CONSTRAINTS SPLIT ($ucn cases; the stuck set's Kind/Blocker pairs)\n";
print "  by constraint kinds:\n";
printf "    %4d  %s\n", $uc_kind{$_}, $_ for sort { $uc_kind{$b} <=> $uc_kind{$a} || $a cmp $b } keys %uc_kind;
print "  by Kind/Blocker set:\n";
for my $k (sort { $uc_set{$b} <=> $uc_set{$a} || $a cmp $b } keys %uc_set) {
  printf "    %4d  {%s}\n          %s\n", $uc_set{$k}, $k, join(' ', sort @{$uc_rows{$k}});
}
print "\nWRONG-REJECTS (exit 42 on a Succeed case; agda accepts it) ", scalar(@wrong), "\n";
print "  $_\n" for sort @wrong;
print "\nBOTH-REJECT (exit 42 on a Succeed case agda 2.9.0 rejects too; known-version-skew.txt) ", scalar(@parity), "\n";
print "  $_\n" for sort @parity;
print "\nOTHER NON-ZERO (timeout 124, OOM-at-cap 137, signals) ", scalar(@other), "\n";
print "  $_\n" for sort @other;
print "\nCASES PER REASON\n";
for my $k (sort { $ff{$b} <=> $ff{$a} || $a cmp $b } keys %ff) {
  print "  [$ff{$k}] $k\n    ", join(' ', sort @{$rows{$k}}), "\n";
}
