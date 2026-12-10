#!/usr/bin/env perl
# analyse.pl RAGDA_OUTDIR [REF_OUTDIR] : first-divergence census of the simple
# interaction cases, from the transcripts `run.sh` kept.
#
# For each case:
#
#   * PASS iff the filtered transcript equals the golden word for word -- the
#     exact `score.sh` criterion (filterOutput + T.words), transcribed below.
#   * Otherwise the transcript and the golden are compared LINE by line (each
#     line is one Emacs response; the `\n`s inside strings are escaped) and the
#     first differing line is classified.  Two passes:
#       raw    first line that differs at all;
#       norm   first line that differs after normalising meta numbers (_123),
#              source positions (:3,5-9 / :3.5-3.9) and every number inside a
#              highlighting line.  If only `raw` differs, the case is a
#              NORM-ONLY case and the bucket says what kind of number moved.
#     Normalisation is used to FIND the first substantive divergence; it never
#     shortens the key: the fine key keeps the first differing words, tails
#     included (the census tail trap).
#   * The divergent golden line is attributed to the command (the .in line)
#     that produced it.  The golden has its `Agda2>` prompts filtered away, so
#     the attribution comes from the reference agda transcript (REF_OUTDIR,
#     made by `REF=1 run.sh`) when its filtered lines agree with the golden up
#     to that point; else from our own prompts (marked `~`).
#
# Classification (column `div`):
#   REFUSED      our line at the divergence carries "is not implemented in
#                this port" -- an exit-86 refusal surfaced as an *Error*.
#   VERDICT-REJ  golden line is not an error, ours is an *Error* (a wrong reject
#                or crash-as-error at that command).
#   VERDICT-ACC  golden is an *Error*, ours is not.  For Cmd_load this is the
#                interaction face of a wrong accept: check it first.
#   TRUNCATED    our transcript ends early (timeout/crash/exit code in detail).
#   EXTRA-OUTPUT the golden ends, we keep talking.
#   MISSING-LINE the golden line is absent in ours, the next one lines up.
#   EXTRA-LINE   we emit a line the golden does not have, the next lines up.
#   DIFF-KIND    a different response kind, neither of the above.
#   PAYLOAD      same response kind, different text (pretty-printing, goal
#                type, error text, case-split clauses ...).
#
# Output: <RAGDA_OUTDIR>/census.tsv, one row per case:
#   case  status  cmd  div  gkind  okind  line#  detail
# and on stdout the coarse and fine histograms.
use strict; use warnings;
use utf8;
binmode STDOUT, ':encoding(UTF-8)';
my ($dir, $ref) = @ARGV;
die "usage: $0 RAGDA_OUTDIR [REF_OUTDIR]\n" unless $dir && -d $dir;

sub slurp { my $f = shift; open my $h, '<:encoding(UTF-8)', $f or return undef; local $/; my $s = <$h>; close $h; return $s }
sub firstline { my $s = slurp(shift) // ''; chomp(my ($l) = split /\n/, $s); return $l // '' }

# `filterOutput` (test/Interaction/Simple/Tests.hs), as transcribed by
# score.sh's interaction_filter, applied to one line.  $rd is the directory the
# run happened in (the corpus itself for ragda, a copy for the reference).
sub filt {
  my ($l, $rd) = @_;
  (my $par = $rd) =~ s{/interaction$}{/};
  $l =~ s/\\n/ /g;
  $l =~ s/Agda2> //g;
  $l =~ s/\Q$rd\E\///g;
  $l =~ s/\Q$rd\E//g;
  $l =~ s/\Q$par\E/..\//g;
  $l =~ s{[^ ("]*lib.prim}{agda-default-include-path}g;
  $l =~ s{\(agda2-highlight-load-and-delete-action .*\)}{(agda2-highlight-load-and-delete-action)}g;
  $l =~ s/[.]hs:[0-9]+:[0-9]+/.hs:«line»:«col»/g;
  $l =~ s/in Agda?-[.0-9]+(-[[:alnum:]]+)?/«Agda-package»/g;
  $l =~ s/\(agda2-info-action "\*Agda Version\*" "Agda version [.0-9]+(-[[:alnum:]]+(-[[:alnum:]]+)?)?" nil\)/(agda2-info-action "*Agda Version*" "Agda version «Agda-version»" nil)/g;
  $l =~ s/\s+/ /g; $l =~ s/^ //; $l =~ s/ $//;
  return $l;
}

# Raw transcript -> (filtered lines, command index per line).  Every `Agda2> `
# is one prompt, printed before the next command is read, so the output that
# follows the k-th prompt belongs to command k (1-based).
sub transcript {
  my ($raw, $rd) = @_;
  my (@lines, @cmd); my $k = 0;
  for my $l (split /\n/, $raw) {
    while ($l =~ s/^Agda2> //) { $k++ }
    my $f = filt($l, $rd);
    next if $f eq '';
    push @lines, $f; push @cmd, $k;
  }
  return (\@lines, \@cmd);
}

sub norm {
  my $l = shift;
  $l =~ s/\b_\d+\b/_N/g;
  $l =~ s/:\d+[.,]\d+(?:-\d+(?:[.,]\d+)?)?/:POS/g;
  if ($l =~ /agda2-highlight-add-annotations/) { $l =~ s/\d+/N/g }
  return $l;
}

sub kind {
  my $l = shift // return 'EOF';
  my $k;
  if ($l =~ /^\(\(last \. \d+\) \. \((agda2-[\w-]+)/) { $k = $1 }
  elsif ($l =~ /^\((agda2-[\w-]+)/) { $k = $1 }
  else { return 'TEXT' }
  $k =~ s/^agda2-//; $k =~ s/-action$//;
  if ($k eq 'info' && $l =~ /^\S+ "\*([^*]+)\*"/) { $k = "info:$1" }
  elsif ($k eq 'info' && $l =~ /agda2-info-action "\*([^*]+)\*"/) { $k = "info:$1" }
  return $k;
}

# Indices of our lines from $k to the end of the command that produced line $k.
sub block {
  my ($oc, $k) = @_;
  my @b = ($k);
  push @b, $b[-1] + 1 while defined $oc->[$b[-1] + 1] && $oc->[$b[-1] + 1] == $oc->[$k];
  return @b;
}

sub is_error { my $l = shift // ''; return $l =~ /agda2-info-action "\*Error\*"/ }

sub word_diff {  # first differing word of two lines, with a short tail each
  my ($g, $o) = @_;
  my @g = split / /, $g; my @o = split / /, $o;
  my $i = 0; $i++ while $i < @g && $i < @o && $g[$i] eq $o[$i];
  my $gt = join ' ', @g[$i .. ($i + 5 < $#g ? $i + 5 : $#g)];
  my $ot = join ' ', @o[$i .. ($i + 5 < $#o ? $i + 5 : $#o)];
  return "want «$gt» got «$ot»";
}

sub cmdname {
  my ($cmds, $k) = @_;
  return 'none' if !$k || !$cmds;
  my $c = $cmds->[$k - 1] // return "after-last($k)";
  return $1 if $c =~ /\((Cmd_\w+)/ || $c =~ /(Cmd_\w+)/;
  return "cmd$k";
}

open my $tsv, '>:encoding(UTF-8)', "$dir/census.tsv" or die;
my (%coarse, %fine, %status, %cmdh, %divh, %refam);
my $rundir = firstline("$dir/.rundir");
my $idir = firstline("$dir/.idir");
my $refrun = $ref ? firstline("$ref/.rundir") : '';
my @cases = sort map { m{([^/]+)\.rc$}; $1 } glob("$dir/*.rc");
for my $c (@cases) {
  my $raw = slurp("$dir/$c.raw") // '';
  my $rc = firstline("$dir/$c.rc");
  my $stderr = slurp("$dir/$c.stderr") // '';
  # One prompt per command line; blank and `--` comment lines get none.
  my @cmds = grep { /\S/ && !/^\s*--/ } split /\n/, (slurp("$dir/$c.cmds") // "");
  my ($ol, $oc) = transcript($raw, $rundir);
  my $gold = slurp("$idir/$c.out");
  my @gl = defined $gold ? (grep { $_ ne '' } map { s/\s+/ /gr =~ s/^ //r =~ s/ $//r } split /\n/, $gold) : ('<no-golden-out-file>');

  # score.sh's criterion: word lists equal.
  my @ow = map { split / / } @$ol; my @gw = map { split / / } @gl;
  if ("@ow" eq "@gw") { print $tsv join("\t", $c, 'PASS', '-', '-', '-', '-', '-', '-'), "\n"; $status{PASS}++; next }

  my ($rl, $rcm);
  if ($ref && -f "$ref/$c.raw") { ($rl, $rcm) = transcript(slurp("$ref/$c.raw"), $refrun) }

  # first raw divergence
  my $n = @gl > @$ol ? scalar @gl : scalar @$ol;
  my $kr = 0; $kr++ while $kr < $n && defined $gl[$kr] && defined $ol->[$kr] && $gl[$kr] eq $ol->[$kr];
  my @gn = map { norm($_) } @gl; my @on = map { norm($_) } @$ol;
  my $k = $kr; $k++ while $k < $n && defined $gn[$k] && defined $on[$k] && $gn[$k] eq $on[$k];

  my ($div, $detail, $gk, $ok);
  my $status = 'FAIL';
  if ($k >= $n) {
    # Differs only in normalised numbers.
    $status = 'FAIL';
    $gk = kind($gl[$kr]); $ok = kind($ol->[$kr]);
    my $what = $gl[$kr] =~ /agda2-highlight/ ? 'highlight-numbers' :
               ($gl[$kr] =~ /\b_\d+/ || $ol->[$kr] =~ /\b_\d+/) ? 'meta-numbers' : 'positions';
    $div = "NORM-ONLY:$what"; $detail = word_diff($gl[$kr], $ol->[$kr]);
  } else {
    my ($g, $o) = ($gl[$k], $ol->[$k]);
    $gk = kind($g); $ok = kind($o);
    if (!defined $o) {
      $div = 'TRUNCATED';
      my $why = $rc eq '124' ? 'timeout' : "rc=$rc";
      my ($panic) = $stderr =~ /(panicked at[^\n]*|thread '[^']*' [^\n]*|error: [^\n]*)/;
      $why .= " $panic" if $panic;
      $detail = "$why; want «" . substr($g, 0, 80) . "»";
    } elsif (!defined $g) {
      $div = 'EXTRA-OUTPUT'; $detail = substr($o, 0, 120);
    } elsif (grep({ defined $ol->[$_] && $ol->[$_] =~ /is not implemented in this port/ } block($oc, $k))) {
      # A refusal anywhere in our output for the command that produced line
      # $k is the reason for the divergence, even behind a status line.
      my ($ri) = grep { $ol->[$_] =~ /is not implemented in this port/ } block($oc, $k);
      my $r = $ol->[$ri];
      $div = 'REFUSED'; $ok = kind($r);
      # "<Cmd> is not implemented in this port of Agda: <stage>: <why>. No
      # result is reported rather than a possibly incorrect one." -- the key
      # is the refusing command plus the reason between the two.  A refusal
      # without a detail says "it needs <subsystem>, ...".
      my ($rc_cmd) = $r =~ /(\S+) is not implemented in this port/;
      my ($why) = $r =~ /is not implemented in this port of Agda: (.*?)\. No result is reported rather than a possibly incorrect one\./;
      $why = undef if defined $why && $why =~ /^it needs /;
      $why //= 'no detail';
      $why =~ s/\(in an OPTIONS pragma at [^)]*\)/(in an OPTIONS pragma)/g;
      $why =~ s{/\S+/}{}g;
      $why =~ s/\b\d+\b/N/g;
      $detail = "$rc_cmd: " . substr($why, 0, 150);
    } elsif (is_error($g) && (my ($ei) = grep { is_error($ol->[$_]) } block($oc, $k))) {
      # Both sides reject at this command; ours differs in text, or prints
      # something else first.
      $div = $ei == $k ? 'PAYLOAD' : 'EXTRA-LINE'; $ok = kind($ol->[$ei]);
      $detail = word_diff($g, $ol->[$ei]);
    } elsif (!is_error($g) && (my ($ej) = grep { is_error($ol->[$_]) } block($oc, $k))) {
      $div = 'VERDICT-REJ'; $ok = kind($ol->[$ej]);
      ($detail) = $ol->[$ej] =~ /"\*Error\*" "(.*)" nil\)/; $detail //= $ol->[$ej];
      $detail =~ s/^\S+:\d+[.,]\d+(-\d+([.,]\d+)?)?: //; $detail = substr($detail, 0, 160);
    } elsif (is_error($g)) {
      $div = 'VERDICT-ACC'; $detail = "want «" . substr($g, 0, 120) . "»";
    } elsif ($gk ne $ok) {
      if (defined $gn[$k + 1] && $on[$k] eq $gn[$k + 1]) { $div = 'MISSING-LINE'; $detail = substr($g, 0, 120) }
      elsif (defined $on[$k + 1] && $on[$k + 1] eq $gn[$k]) { $div = 'EXTRA-LINE'; $detail = substr($o, 0, 120) }
      else { $div = 'DIFF-KIND'; $detail = word_diff($g, $o) }
    } else {
      $div = 'PAYLOAD'; $detail = word_diff($g, $o);
    }
    $kr = $k;
  }
  # Attribute golden line $kr to a command.
  my $ci; my $mark = '';
  if ($rl) {
    my $agree = 1;
    for my $i (0 .. $kr) { last if $i > $#gl; if (!defined $rl->[$i] || $rl->[$i] ne $gl[$i]) { $agree = 0; last } }
    $ci = $rcm->[$kr] if $agree;
  }
  if (!defined $ci) { $ci = $oc->[$kr] // ($oc->[-1] // 0); $mark = '~' }
  my $cmd = cmdname(\@cmds, $ci) . $mark;
  (my $cmdkey = $cmd) =~ s/~$//;
  $detail =~ s/\t/ /g;
  print $tsv join("\t", $c, $status, $cmd, $div, $gk, $ok, $kr + 1, $detail), "\n";
  $status{$status}++;
  (my $dk = $div) =~ s/:.*//;
  my $key = "$cmdkey | $div | $gk" . ($gk ne $ok ? " -> $ok" : '');
  $coarse{$key}++; $cmdh{$cmdkey}++; $divh{$dk}++;
  (my $fd = $detail) =~ s/\b\d+\b/N/g;
  $fine{"$key | " . substr($fd, 0, 140)}++;
  if ($div eq 'REFUSED') {
    # Family: the reason with its variable payload ({constraint kinds}, the
    # tail after the first clause) folded, so near-identical refusals group.
    (my $fam = $fd) =~ s/\{[^}]*\}/{...}/g;
    $fam =~ s/^(\S+: (?:typecheck: )?)(?:the module has goals and )?(?:printing them needs )?/$1/;
    $fam =~ s/[,(].*$//;
    $refam{substr($fam, 0, 90)}++;
  }
}
close $tsv;
my $tot = 0; $tot += $_ for values %status;
printf "cases %d  pass %d  fail %d\n", $tot, $status{PASS} // 0, $tot - ($status{PASS} // 0);
for my $h ([\%divh, 'by divergence kind'], [\%cmdh, 'by command at first divergence'], [\%refam, 'REFUSED families (reason, payload folded)'], [\%coarse, 'coarse buckets (command | divergence | golden kind [-> ours])'], [\%fine, 'fine buckets (with first differing words, numbers -> N)']) {
  my ($m, $t) = @$h;
  print "\n--- $t\n";
  my $i = 0;
  for my $k (sort { $m->{$b} <=> $m->{$a} || $a cmp $b } keys %$m) { printf "%5d  %s\n", $m->{$k}, $k; last if ++$i >= ($t =~ /fine/ ? 60 : 40) }
}
