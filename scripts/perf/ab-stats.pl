#!/usr/bin/env perl
# ab-stats.pl <runs.tsv> <cases.tsv-to-write> [<bootstrap resamples>]
#
# The summary of scripts/perf/ab.sh, re-runnable on a kept runs.tsv
# (case side rep exit cpu_s rss_kb instructions).  Per case and side:
#   instr  median instructions retired (user space; deterministic to ~0.01%)
#   cpu    user+sys, floored at 1 ms; the columns are per-side medians, but
#          the case's ratio is the median over reps i of B_i/A_i, the two
#          runs of rep i being back to back.  On this SMT box a run whose
#          sibling hyperthread is busy costs ~1.6x, so a case's times are
#          bimodal; adjacent runs share the load state more often than not.
#          Measured on two A/A runs (sd of per-case log ratio): paired median
#          0.06/0.09, ratio of medians 0.13/0.13, ratio of minima 0.06/0.17.
#   rss    median peak RSS.
# Ratios are B/A.  Overall: geomean of per-case ratios, with a 95% percentile
# bootstrap interval resampling cases (fixed seed).  Cases flagged EXIT-MISMATCH
# are left out of the aggregates.  Exit 4 if any case's exit
# codes differ between A and B or between runs of one side.
use strict; use warnings;
my ($runs, $cases_out, $boot) = @ARGV;
$boot //= 4000;
my (%cpu, %rss, %ins, %ex, %pr, @order, %seen);
open my $fh, '<', $runs or die "ab-stats: $runs: $!\n";
while (<$fh>) {
    chomp; my ($c, $s, $r, $e, $t, $m, $i) = split /\t/;
    push @order, $c unless $seen{$c}++;
    push @{$ex{$c}{$s}}, $e;
    next if !defined $t || $t eq 'NA';
    push @{$cpu{$c}{$s}}, ($t < 0.001 ? 0.001 : $t);
    $pr{$c}{$r}{$s} = ($t < 0.001 ? 0.001 : $t);
    push @{$rss{$c}{$s}}, $m;
    push @{$ins{$c}{$s}}, $i if defined $i && $i ne 'NA';
}
sub med { my @v = sort { $a <=> $b } @_; return undef unless @v; my $n = @v;
    return $n % 2 ? $v[($n - 1) / 2] : ($v[$n / 2 - 1] + $v[$n / 2]) / 2 }
my (@lc, @lr, @li, @rows, @mis);
my ($slow, $fast, $sgs, $sgf, $islow) = (0, 0, 0, 0, 0);
open my $co, '>', $cases_out or die "ab-stats: $cases_out: $!\n";
print $co join("\t", qw(case a_cpu b_cpu cpu_ratio a_rss b_rss rss_ratio a_instr b_instr instr_ratio a_exit b_exit flag)), "\n";
for my $c (@order) {
    my %da = map { $_ => 1 } @{$ex{$c}{A} // []};
    my %db = map { $_ => 1 } @{$ex{$c}{B} // []};
    my $xa = join('/', sort keys %da); my $xb = join('/', sort keys %db);
    my $flag = ($xa eq $xb && keys(%da) == 1) ? 'ok' : 'EXIT-MISMATCH';
    push @mis, "$c(A=$xa B=$xb)" if $flag ne 'ok';
    my ($ac, $bc) = (med(@{$cpu{$c}{A} // []}), med(@{$cpu{$c}{B} // []}));
    my @pq = map { $pr{$c}{$_}{B} / $pr{$c}{$_}{A} } grep { $pr{$c}{$_}{A} && $pr{$c}{$_}{B} } keys %{$pr{$c} // {}};
    my ($ar, $br) = (med(@{$rss{$c}{A} // []}), med(@{$rss{$c}{B} // []}));
    my ($ai, $bi) = (med(@{$ins{$c}{A} // []}), med(@{$ins{$c}{B} // []}));
    if (!defined $ac || !defined $bc || !$ar || !$br) {
        print $co join("\t", $c, ('NA') x 9, $xa, $xb, $flag), "\n"; next }
    my ($q, $qr) = (med(@pq), $br / $ar);
    my $qi = ($ai && $bi) ? $bi / $ai : undef;
    printf $co "%s\t%.4f\t%.4f\t%.4f\t%d\t%d\t%.4f\t%s\t%s\t%s\t%s\t%s\t%s\n", $c, $ac, $bc, $q,
        $ar, $br, $qr, $ai // 'NA', $bi // 'NA', defined $qi ? sprintf('%.5f', $qi) : 'NA', $xa, $xb, $flag;
    # A case whose exit code changed did different work (e.g. a refusal
    # became an accept): its ratios are in cases.tsv but not in the
    # aggregates, where one such case can move the geomean by 1%.
    next if $flag ne 'ok';
    $slow++ if $q > 1.05; $fast++ if $q < 1 / 1.05; $sgs++ if $q > 1; $sgf++ if $q < 1;
    $islow++ if defined $qi && $qi > 1.01;
    push @lc, log $q; push @lr, log $qr; push @li, log $qi if defined $qi;
    push @rows, [$c, $q, $ac, $bc, $qr, $ar, $br, $qi // 1, $ai // 0, $bi // 0];
}
close $co;
sub gm { my $s = 0; $s += $_ for @_; return exp($s / @_) }
sub ci { my @l = @_; my @g; srand(20261029);
    for (1 .. $boot) { my $s = 0; $s += $l[int rand @l] for 1 .. @l; push @g, exp($s / @l) }
    @g = sort { $a <=> $b } @g; return ($g[int(0.025 * $boot)], $g[int(0.975 * $boot) - 1]) }
sub signp { my ($x, $m) = @_; return 1 if $m == 0; my $k = $x < $m - $x ? $x : $m - $x;
    my ($p, $t) = (0, 1); for my $i (0 .. $m) { $p += $t if $i <= $k; $t = $t * ($m - $i) / ($i + 1) }
    $p = 2 * $p / 2 ** $m; return $p > 1 ? 1 : $p }
my $n = @lc;
if ($n == 0) { print 'AB cases=0 exit-mismatch=', scalar(@mis), "\n" } else {
    my ($cl, $ch) = ci(@lc); my ($rl, $rh) = ci(@lr);
    my $instr = 'instr-ratio=NA';
    if (@li) { my ($il, $ih) = ci(@li); $instr = sprintf 'instr-ratio=%.4f [%.4f,%.4f]', gm(@li), $il, $ih }
    printf "AB cases=%d k=%s cpu-ratio=%.3f [%.3f,%.3f] %s rss-ratio=%.3f [%.3f,%.3f] slower>5%%=%d faster>5%%=%d instr-slower>1%%=%d exit-mismatch=%d\n",
        $n, $ENV{K} // 5, gm(@lc), $cl, $ch, $instr, gm(@lr), $rl, $rh, $slow, $fast, $islow, scalar @mis;
    printf "AB-SIGN cpu: B slower in %d/%d, faster in %d/%d (two-sided sign-test p=%.3g)\n",
        $sgs, $n, $sgf, $n, signp($sgs, $sgs + $sgf);
    my $top = $n < 5 ? $n : 5;
    my @w = sort { $b->[1] <=> $a->[1] } @rows;
    print 'AB-WORST-CPU:', (map { sprintf ' %s(%.2fx %.3fs/%.3fs)', @$_[0 .. 3] } @w[0 .. $top - 1]), "\n";
    print 'AB-BEST-CPU:', (map { sprintf ' %s(%.2fx %.3fs/%.3fs)', @$_[0 .. 3] } (reverse @w)[0 .. $top - 1]), "\n";
    my @wi = sort { $b->[7] <=> $a->[7] } @rows;
    print 'AB-WORST-INSTR:', (map { sprintf ' %s(%.3fx %.0fM/%.0fM)', $_->[0], $_->[7], $_->[8] / 1e6, $_->[9] / 1e6 } @wi[0 .. $top - 1]), "\n";
    my @wr = sort { $b->[4] <=> $a->[4] } @rows;
    print 'AB-WORST-RSS:', (map { sprintf ' %s(%.2fx %dK/%dK)', @$_[0, 4, 5, 6] } @wr[0 .. $top - 1]), "\n";
}
print 'AB-EXIT-MISMATCH:', (map { " $_" } @mis), "\n" if @mis;
print "AB-TABLE: $cases_out\n";
exit(@mis ? 4 : 0);
