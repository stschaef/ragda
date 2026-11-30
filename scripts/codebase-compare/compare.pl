#!/usr/bin/env perl
# compare.pl <lib> <graph.tsv> <agda.tsv> <ragda.tsv> <out.tsv>   (summary on stdout)
#
# Per-module agda-vs-ragda table and the library summary (see run.sh).
# Row format of agda.tsv / ragda.tsv:
#   module ri relpath status exit cpu_s maxrss_kb wall_s why
# status: ok | exit<N> | timeout | oom | sig<N> | skipped-budget
#
# Classes (agda is the reference):
#   WRONG-ACCEPT   agda rejects, ragda exits 0           -- the unacceptable one
#   accept         both accept
#   REFUSED        agda accepts, ragda 86
#   WRONG-REJECT   agda accepts, ragda 42
#   CRASH/TIMEOUT/OOM  agda accepts, ragda anything else
#   reject         both reject (ragda 42);  reject-refused (ragda 86) -- safe
#   agda-unknown   agda timed out / crashed / was skipped
#
# Blockers are normalised, not truncated (the census tail trap; same
# approach as scripts/refusal-census/rank.pl and cubical-census/firstfire.pl).
# CONE-WEIGHTED: a module whose own message is a cascade (an import was
# refused) is charged to the root blockers of the imports the message names,
# or failing that of its non-accepted direct imports in the graph; so each
# root blocker counts every agda-accepted module it keeps ragda from.
use strict; use warnings;
binmode STDOUT, ':encoding(UTF-8)';
my ($lib, $graph, $agda, $ragda, $outtsv) = @ARGV;

sub rd {
  my ($p) = @_; my (%h, $hdr);
  open my $f, '<:encoding(UTF-8)', $p or die "$p: $!";
  while (<$f>) {
    chomp; if (/^#/) { $hdr = $_; next; }
    my @c = split /\t/, $_, -1;
    $h{$c[0]} = { st => $c[3], ec => $c[4], cpu => $c[5], rss => $c[6], wall => $c[7], why => $c[8] // '' };
  }
  return (\%h, $hdr);
}
my (@order, %imps, %ri);
open my $g, '<:encoding(UTF-8)', $graph or die;
while (<$g>) { chomp; my @c = split /\t/, $_, -1; push @order, $c[1]; $ri{$c[1]} = $c[3]; $imps{$c[1]} = [split ' ', $c[4] // '']; }
close $g;
my ($A, $ahdr) = rd($agda); my ($R, $rhdr) = rd($ragda);

sub norm {
  my $m = shift // '';
  $m =~ s/^ragda: //; $m =~ s/^unimplemented: //; $m =~ s/^(typecheck|scope-check|parse): //;
  $m =~ s/^this module's own post-passes are all discharged, but the imported module \S+ is not certifiable by this build: /IMPORT NOT CERTIFIABLE: /;
  $m =~ s/, but only because .*$/ [CASCADE]/;
  $m =~ s/; the \d+ imported module.*$//;
  $m =~ s/; \d+ metavariable\(s\) still open.*$//;
  $m =~ s/\s*\(agda_tc::[^)]*\)//g;
  $m =~ s/ is not implemented\b//;
  $m =~ s/in an OPTIONS pragma at [^\s)]+/in an OPTIONS pragma at _/g;
  $m =~ s/ at \/\S+:[\d.\-]+/ at _/g;
  $m =~ s/\/\S+\.(?:agda|lagda[.\w]*|agda-lib)(?::[\d.,\-]+)?/_PATH_/g;
  $m =~ s/\/home\/\S+/_PATH_/g;
  $m =~ s/reached neither the option record nor the unhonoured list.*$/reached neither the option record nor the unhonoured list: _/;
  $m =~ s/(Missing field|variable|The record type|Duplicate field in record:|have the field) \S+/$1 _/g;
  $m =~ s/(Not in scope:) \S+/$1 _/g;
  $m =~ s/reported (\w+)\("([^"]{0,40})[^"]*"\)/reported $1("$2...")/;
  $m =~ s/reported UnsolvedConstraints\{[^}]*\}/reported UnsolvedConstraints{...}/;
  $m =~ s/`[^`]*`/`_`/g;
  $m =~ s/\b\d+\b/N/g;
  $m =~ s/\s+/ /g; $m =~ s/^ //; $m =~ s/ $//;
  return substr($m, 0, 240);
}
sub is_cascade { my $w = shift; return $w =~ /but only because|import cone with holes|imported module|could not be loaded|has no definition in the signature/ }

my (%cls, %own, %roots, @rows, %count, %ff, %cw, @wrongacc, @wrongrej, @crash, @unverified);
for my $m (@order) {
  my $a = $A->{$m}; my $r = $R->{$m};
  next unless $a && $r;
  my $c;
  my $ast = $a->{st};
  if ($ast eq 'ok') {
    if    ($r->{st} eq 'ok')      { $c = 'accept'; }
    elsif ($r->{st} eq 'exit86')  { $c = 'REFUSED'; }
    elsif ($r->{st} eq 'skipped-cascade') { $c = 'REFUSED-CASCADE'; }
    elsif ($r->{st} eq 'exit42')  { $c = 'WRONG-REJECT'; }
    elsif ($r->{st} eq 'timeout') { $c = 'TIMEOUT'; }
    elsif ($r->{st} eq 'oom')     { $c = 'OOM'; }
    else                          { $c = 'CRASH'; }
  } elsif ($ast =~ /^exit/) {
    if    ($r->{st} eq 'ok')      { $c = 'WRONG-ACCEPT'; }
    elsif ($r->{st} eq 'exit42')  { $c = 'reject'; }
    elsif ($r->{st} eq 'exit86')  { $c = 'reject-refused'; }
    elsif ($r->{st} eq 'skipped-cascade') { $c = 'reject-refused'; }
    else                          { $c = 'reject-other'; }
  } else { $c = 'agda-unknown'; }
  $cls{$m} = $c; $count{$c}++;
  my $o = '';
  if ($r->{st} ne 'ok') {
    $o = $r->{st} =~ /^exit(86|42)$/ ? norm($r->{why}) : $r->{st} eq 'skipped-cascade' ? '(not run: an import was not accepted) [CASCADE]' : uc($r->{st});
  }
  $own{$m} = $o;
  # Root blockers (only for modules ragda does not accept).
  if ($r->{st} ne 'ok') {
    my %rs;
    if (($r->{st} =~ /^exit(86|42)$/ && is_cascade($r->{why})) || $r->{st} eq 'skipped-cascade' || ($r->{st} =~ /^(timeout|oom)$/ && grep { exists $R->{$_} && $R->{$_}{st} ne 'ok' } @{$imps{$m}})) {
      my @named = grep { exists $R->{$_} && $R->{$_}{st} ne 'ok' } (($r->{why} =~ /^imports not accepted: (.*)/ ? split(' ', $1) : ()), $r->{why} =~ /because ([\w.'\-]+) \(/g, $r->{why} =~ /([A-Z][\w.'\-]+) \(\d+ decl/g);
      my @src = @named ? @named : grep { exists $R->{$_} && $R->{$_}{st} ne 'ok' } @{$imps{$m}};
      for my $i (@src) { $rs{$_} = 1 for keys %{$roots{$i} // {}}; }
    }
    $rs{$o} = 1 unless %rs;
    $roots{$m} = \%rs;
    if ($c =~ /^(REFUSED|REFUSED-CASCADE|WRONG-REJECT|TIMEOUT|OOM|CRASH)$/) {
      $ff{$o}++; $cw{$_}++ for keys %rs;
    }
  }
  push @wrongacc, "$m\tagda: $a->{st} $a->{why}" if $c eq 'WRONG-ACCEPT';
  # agda gave no verdict (timeout, crash, budget skip) and ragda accepted: not a
  # wrong accept we can see, but not parity either, so it is listed by name.
  push @unverified, "$m\tagda: $a->{st}" if $c eq 'agda-unknown' && $r->{st} eq 'ok';
  push @wrongrej, "$m\t$r->{why}" if $c eq 'WRONG-REJECT';
  push @crash, "$m\t$c\t$r->{st}\t" . substr($r->{why}, 0, 200) if $c =~ /^(TIMEOUT|OOM|CRASH)$/;
  push @rows, join("\t", $m, ($ri{$m} ? "dep$ri{$m}" : 'lib'), $c, $a->{st}, $a->{why}, $r->{st}, $o,
                   $a->{cpu}, $r->{cpu}, $a->{rss}, $r->{rss}, join(' | ', sort keys %{$roots{$m} // {}}));
}

open my $t, '>:encoding(UTF-8)', $outtsv or die;
print $t join("\t", qw(module origin class agda_status agda_why ragda_status ragda_reason agda_cpu ragda_cpu agda_rss_kb ragda_rss_kb root_blockers)), "\n";
print $t "$_\n" for @rows;
close $t;

# Perf over modules both accept.
my ($n, $lc, $lr, $ca, $cr, $ra, $rr, $mra, $mrr) = (0) x 9;
for my $m (@order) {
  next unless ($cls{$m} // '') eq 'accept';
  my ($a, $r) = ($A->{$m}, $R->{$m});
  next if grep { !defined $_ || $_ eq 'NA' || $_ eq '' } ($a->{cpu}, $r->{cpu}, $a->{rss}, $r->{rss});
  $n++;
  my $fa = $a->{cpu} < 0.01 ? 0.01 : $a->{cpu}; my $fr = $r->{cpu} < 0.01 ? 0.01 : $r->{cpu};
  $lc += log($fr / $fa); $lr += log($r->{rss} / $a->{rss});
  $ca += $a->{cpu}; $cr += $r->{cpu};
  $mra = $a->{rss} if $a->{rss} > $mra; $mrr = $r->{rss} if $r->{rss} > $mrr;
}
my ($tca, $tcr) = (0, 0);
for my $m (@order) {
  $tca += $A->{$m}{cpu} if $A->{$m} && $A->{$m}{cpu} =~ /^[\d.]+$/;
  $tcr += $R->{$m}{cpu} if $R->{$m} && $R->{$m}{cpu} =~ /^[\d.]+$/;
}

my @libm = grep { exists $cls{$_} && !$ri{$_} } @order;
my $aacc = grep { $A->{$_}{st} eq 'ok' } keys %cls;
my $both = $count{accept} // 0;
print "codebase-compare: $lib  (", scalar(keys %cls), " modules: ", scalar(@libm), " own + ", scalar(keys %cls) - @libm, " reached in dependencies)\n";
print "$ahdr\n$rhdr\n\n";
if (@wrongacc) {
  print "!!!!!!!! WRONG ACCEPTS: ", scalar(@wrongacc), " (agda rejects, ragda exits 0) !!!!!!!!\n";
  print "  $_\n" for @wrongacc; print "\n";
} else { print "WRONG ACCEPTS: none\n\n"; }
print "UNVERIFIED ACCEPTS (agda gave no verdict, ragda exits 0): ", scalar(@unverified), "\n"; print "  $_\n" for @unverified; print "\n";
printf "PARITY: ragda accepts %d of the %d modules agda accepts (%.1f%%)\n", $both, $aacc, $aacc ? 100 * $both / $aacc : 0;
print "CLASSES\n"; printf "  %-15s %5d\n", $_, $count{$_} for sort keys %count;
my %libc; $libc{$cls{$_}}++ for @libm;
print "  own modules only: ", join(', ', map { "$_ $libc{$_}" } sort keys %libc), "\n\n";
print "WRONG REJECTS (agda accepts, ragda 42): ", scalar(@wrongrej), "\n"; print "  $_\n" for @wrongrej;
print "\nCRASH / TIMEOUT / OOM (agda accepts): ", scalar(@crash), "\n"; print "  $_\n" for @crash;
print "\nCONE-WEIGHTED ROOT BLOCKERS (agda-accepted modules each root blocker keeps ragda from)\n";
my $k = 0;
for my $b (sort { $cw{$b} <=> $cw{$a} || $a cmp $b } keys %cw) { printf "  %5d  %s\n", $cw{$b}, $b; last if ++$k >= 40; }
print "\nFIRST-FIRE (each non-accepted module's own normalised message; cascades marked [CASCADE])\n";
$k = 0;
for my $b (sort { $ff{$b} <=> $ff{$a} || $a cmp $b } keys %ff) { printf "  %5d  %s\n", $ff{$b}, $b; last if ++$k >= 40; }
print "\nPERF (ragda / agda; per-module runs with warm interfaces; cpu = user+sys)\n";
if ($n) {
  printf "  over the %d modules both accept: geomean cpu ratio %.3f, geomean maxrss ratio %.3f\n", $n, exp($lc / $n), exp($lr / $n);
  printf "  summed cpu over those: agda %.1fs, ragda %.1fs (ratio %.3f); peak rss agda %d MB, ragda %d MB\n", $ca, $cr, $ca ? $cr / $ca : 0, $mra / 1024, $mrr / 1024;
  # The per-module distribution: a geomean hides whether a few modules or
  # all of them are slow.  Ratios use the same 0.01s floor as the geomean.
  my @r;
  for my $m (@order) {
    next unless ($cls{$m} // '') eq 'accept';
    my ($a, $r) = ($A->{$m}, $R->{$m});
    next unless $a->{cpu} =~ /^[\d.]+$/ && $r->{cpu} =~ /^[\d.]+$/;
    my $fa = $a->{cpu} < 0.01 ? 0.01 : $a->{cpu}; my $fr = $r->{cpu} < 0.01 ? 0.01 : $r->{cpu};
    push @r, [$fr / $fa, $m, $a->{cpu}, $r->{cpu}];
  }
  my @s = sort { $a->[0] <=> $b->[0] } @r;
  my $q = sub { my $p = shift; $s[int($p * $#s + 0.5)][0] };
  printf "  cpu ratio quantiles: p10 %.3f  p25 %.3f  median %.3f  p75 %.3f  p90 %.3f  max %.3f\n",
    $q->(0.10), $q->(0.25), $q->(0.5), $q->(0.75), $q->(0.9), $s[-1][0];
  my $nslow = grep { $_->[0] > 1 } @s;
  print "  modules where ragda is slower than agda: $nslow\n";
  print "  worst 10 by cpu ratio (ratio, agda s, ragda s, module):\n";
  printf "    %7.2f  %7.2f  %7.2f  %s\n", $_->[0], $_->[2], $_->[3], $_->[1] for reverse @s[($#s > 9 ? $#s - 9 : 0) .. $#s];
  my @abs = sort { $b->[3] <=> $a->[3] } @r;
  print "  worst 10 by ragda cpu (ratio, agda s, ragda s, module):\n";
  printf "    %7.2f  %7.2f  %7.2f  %s\n", $_->[0], $_->[2], $_->[3], $_->[1] for @abs[0 .. ($#abs < 9 ? $#abs : 9)];
} else { print "  no module accepted by both\n"; }
printf "  whole library (every module, any verdict): agda cpu %.1fs, ragda cpu %.1fs\n", $tca, $tcr;
