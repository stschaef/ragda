#!/usr/bin/env perl
# fail-rank.pl <out-of-scope.tsv> <run dir> <agda test/Fail dir>
#
# <run dir>/metrics.tsv is sweep-parallel.sh's census=1 fail output
# (exit, basename, cpu, rss, wall, why); <run dir>/logs/fail.<basename>.log is
# the case's whole output.  Scoring is scripts/score.sh's: a case with a named
# golden passes iff exit 42 and golden_key(output) == golden_key(.err), where
# golden_key is the first `error: [NAME]`, else the first `warning: -W[no]NAME`.
# Transcript goldens (`ret > ...`) are reported by exit code only: score.sh
# compares them word for word, which this census does not redo.
use strict; use warnings; binmode STDOUT, ":encoding(UTF-8)";
my ($scope, $run, $faildir) = @ARGV;
my %out;
open my $s, '<', $scope or die "$scope: $!";
while (<$s>) { chomp; my ($suite, $n) = split /\t/; $out{$n} = 1 if $suite eq 'Fail'; }
close $s;

# rank.pl's norm(), verbatim (the census tail trap: normalise, never truncate
# below 240 characters).
sub norm {
  my $m = shift // '';
  $m =~ s/^ragda: //; $m =~ s/^unimplemented: //; $m =~ s/^typecheck: //;
  $m =~ s/^this module's own post-passes are all discharged, but the imported module \S+ is not certifiable by this build: /IMPORT NOT CERTIFIABLE: /;
  $m =~ s/; the \d+ imported module.*$//;
  $m =~ s/; \d+ metavariable\(s\) still open.*$//;
  $m =~ s/\s*\(agda_tc::[^)]*\)//g;
  $m =~ s/ is not implemented\b//;
  $m =~ s/in an OPTIONS pragma at \S+/in an OPTIONS pragma at _/g;
  $m =~ s/ at \/\S+:[\d.\-]+/ at _/g;
  $m =~ s/\/home\/\S+/_PATH_/g;
  $m =~ s/reached neither the option record nor the unhonoured list.*$/reached neither the option record nor the unhonoured list: _/;
  $m =~ s/(Missing field|variable|The record type|Duplicate field in record:|have the field) \S+/$1 _/g;
  $m =~ s/reported (\w+)\("([^"]{0,40})[^"]*"\)/reported $1("$2...")/;
  $m =~ s/reported UnsolvedConstraints\{[^}]*\}/reported UnsolvedConstraints{...}/;
  $m =~ s/`[^`]*`/`_`/g;
  $m =~ s/\b\d+\b/N/g;
  $m =~ s/\s+/ /g; $m =~ s/^ //; $m =~ s/ $//;
  return substr($m, 0, 240);
}

sub slurp { my $f = shift; open my $h, '<:encoding(UTF-8)', $f or return ''; local $/; my $c = <$h>; close $h; $c // '' }
sub key_of {
  my $t = shift; my ($e, $w);
  for my $l (split /\n/, $t) {
    $e //= $1 if $l =~ /error: \[([^\]]+)\]/;
    $w //= $1 if $l =~ /warning: -W\[no\]([A-Za-z]+)/;
  }
  return defined $e ? "error:$e" : defined $w ? "warning:$w" : '';
}
sub ret_of {
  my $t = shift;
  for my $l (split /\n/, $t) {
    return $1 if $l =~ /^ret > ExitFailure (\d+)/;
    return 0 if $l =~ /^ret > ExitSuccess/;
  }
  return undef;
}

my (%exits, %ff, %ffrows, %wt, %wtrows, @accept, @accept_ok, @other, @trans, @unscore);
my ($n, $skipped, $pass) = (0, 0, 0);
open my $t, '<:encoding(UTF-8)', "$run/metrics.tsv" or die "$run/metrics.tsv: $!";
while (<$t>) {
  chomp; my @f = split /\t/, $_, -1;
  my ($ec, $b, $why) = @f[0, 1, 5];
  (my $stem = $b) =~ s/\.l?agda(\.\w+)?$//;
  if ($out{$stem}) { $skipped++; next; }
  $n++; $exits{$ec}++;
  my $g = slurp("$faildir/$stem.err");
  my $log = slurp("$run/logs/fail.$b.log");
  if ($g eq '') { push @unscore, "$stem\texit $ec"; next; }
  my $gret = ret_of($g);
  if (defined $gret) {
    # Transcript golden.
    if ($ec eq '0') { ($gret eq '0' ? push @accept_ok, $stem : push @accept, "$stem\t(transcript golden ret $gret)"); }
    push @trans, sprintf("%s\tragda exit %s, golden ret %s%s", $stem, $ec, $gret, $ec eq $gret ? ' (ret matches; score compares words)' : '');
    next;
  }
  my $gk = key_of($g);
  if ($gk eq '') { push @unscore, "$stem\texit $ec (no golden key)"; next; }
  my $ok = key_of($log);
  if ($ec eq '42' && $ok eq $gk) { $pass++; next; }
  if ($ec eq '0') { push @accept, "$stem\tgolden $gk"; next; }
  if ($ec eq '86') {
    my ($w) = $log =~ /(unimplemented: [^:\n]+: [^\n]*)/; $w //= $why;
    my $k = norm($w); $ff{$k}++; push @{$ffrows{$k}}, $stem; next;
  }
  if ($ec eq '42') {
    my $k = sprintf "%-40s -> %s", ($ok eq '' ? '(no key)' : $ok), $gk;
    $wt{$k}++; push @{$wtrows{$k}}, $stem; next;
  }
  push @other, "$stem\texit $ec\tgolden $gk";
}
close $t;

my $nff = 0; $nff += $_ for values %ff;
my $nwt = 0; $nwt += $_ for values %wt;
print "Fail census, in scope: $n cases ($skipped out of scope dropped)\n";
printf "PASS (exit 42, key == golden key): %d; transcript goldens: %d (not re-scored)\n", $pass, scalar @trans;
print "EXITS\n"; printf "  exit %-4s %5d\n", $_, $exits{$_} for sort { $a <=> $b } keys %exits;
printf "NON-PASSING: refused(86) %d, wrong name(42) %d, accepted(0) %d [allowed %d], other %d, unscoreable %d\n",
  $nff, $nwt, scalar(@accept) + scalar(@accept_ok), scalar @accept_ok, scalar @other, scalar @unscore;
print "\nWRONG ACCEPTS (exit 0, golden rejects) ", scalar(@accept), "\n";
print "  $_\n" for sort @accept;
print "  allowed (golden records ExitSuccess): ", join(' ', sort @accept_ok), "\n";
print "\nFIRST-FIRE (exit 86, normalised first refusal; count, reason)\n";
for my $k (sort { $ff{$b} <=> $ff{$a} || $a cmp $b } keys %ff) { printf "  %4d  %s\n", $ff{$k}, $k; }
print "\nWRONG NAME (exit 42; ragda key -> golden key)\n";
for my $k (sort { $wt{$b} <=> $wt{$a} || $a cmp $b } keys %wt) { printf "  %4d  %s\n", $wt{$k}, $k; }
print "\nOTHER NON-ZERO (timeout 124, OOM-at-cap 137, signals) ", scalar(@other), "\n";
print "  $_\n" for sort @other;
print "\nTRANSCRIPT GOLDENS ", scalar(@trans), "\n";
print "  $_\n" for sort @trans;
print "\nUNSCOREABLE ", scalar(@unscore), "\n";
print "  $_\n" for sort @unscore;
print "\nCASES PER REFUSAL\n";
for my $k (sort { $ff{$b} <=> $ff{$a} || $a cmp $b } keys %ff) {
  print "  [$ff{$k}] $k\n    ", join(' ', sort @{$ffrows{$k}}), "\n";
}
print "\nCASES PER WRONG NAME\n";
for my $k (sort { $wt{$b} <=> $wt{$a} || $a cmp $b } keys %wt) {
  print "  [$wt{$k}] $k\n    ", join(' ', sort @{$wtrows{$k}}), "\n";
}
