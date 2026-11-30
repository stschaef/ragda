#!/usr/bin/env perl
# report.pl <out-dir>: markdown summary of rows.tsv (stdout).
use strict; use warnings;
my $d = shift or die "usage: report.pl <out-dir>\n";
open my $f, '<:encoding(UTF-8)', "$d/rows.tsv" or die "$d/rows.tsv: $!";
binmode STDOUT, ':encoding(UTF-8)';
my $h = <$f>; chomp $h; my @cols = split /\t/, $h;
my $var = 0; if (open my $rt, "<", "$d/run.txt") { while (<$rt>) { $var = 1 if /^variant mikan-variant/ } }
my $sfx = $var ? '@mikan-variant' : "";
my (@lib, %rows);
while (<$f>) { chomp; my @c = split /\t/, $_, -1; my %r; @r{@cols} = @c;
  push @lib, $r{library} unless grep { $_ eq $r{library} } @lib;
  push @{$rows{$r{library}}}, \%r; }
sub fmt { my $s = shift; return '-' if !defined $s || $s eq '' || $s eq 'NA' || $s eq '-'; $s }
sub mb { my $k = shift; return '-' if !defined $k || $k !~ /^\d+$/; sprintf "%.0f", $k / 1024 }
sub mib { my $b = shift; return '-' if !defined $b || $b !~ /^\d+$/; sprintf "%.1f", $b / 1048576 }
print "# Six-way library build matrix\n\n";
if (open my $r, '<', "$d/run.txt") { print "```\n"; print while <$r>; print "```\n\n"; }
print "Wall/CPU in seconds; RSS = largest process (GNU time), peak = whole scope cgroup incl. page cache, both MB.\n";
print "Rows are one checker run on a generated import-everything file; dependencies are built beforehand by the same checker (jobs=deps rows), outside the timed row.\n\nContent check: for every module, the exported names and types as each checker lists them (interaction command Cmd_show_module_contents_toplevel, run against its own freshly built interfaces); strict = whole text equal, norm = also reading Mikan's `Type` as `Set`, names = same set of names. ragda is checked the same way (its own --interaction, against a scratch copy of its interfaces); a module for which it refuses the command is counted as refused, not retried another way. Fixity is not part of that command's output for any of the three checkers, so fixity is NOT compared.\n\n";
for my $l (@lib) {
  print "## $l\n\n| checker | -j | status | wall s | cpu s | rss MB | peak MB | modules | iface files | iface MiB | content vs agda (names+types) |\n|---|---|---|---|---|---|---|---|---|---|---|\n";
  for my $r (@{$rows{$l}}) {
    print "| ", join(' | ', $r->{checker} . $sfx, $r->{jobs}, $r->{status}, fmt($r->{wall_s}), fmt($r->{cpu_s}), mb($r->{maxrss_kb}), mb($r->{cgroup_peak_kb}),
      fmt($r->{modules}), fmt($r->{iface_files}), mib($r->{iface_bytes}), fmt($r->{content_check})), " |\n";
  }
  print "\n";
  if (open my $mk, '<:encoding(UTF-8)', "$d/$l/mikan-dropped.txt") {
    my @dr = grep { /\S/ } map { chomp; $_ } <$mk>;
    print "Mikan flag rule: ", (@dr ? "dropped from the .agda-lib for Mikan only: " . join('; ', @dr) : "no --no-X flag dropped"), "\n\n";
  }
  if ($var) {
    my $vr = $ENV{VARIANT_ROOT} // ($ENV{RAGDA_WORK} // "$ENV{HOME}/ragda-work") . '/matrix-mikan-src';
    if (open my $ps, '<:encoding(UTF-8)', "$vr/$l/PATCH-STATS.txt") { local $/; my $t = <$ps>; $t =~ s/\s+$//; print "Mikan-variant patch (git repo $vr/$l): $t\n\n"; }
    if (open my $dv, '<:encoding(UTF-8)', "$d/$l/variant-dropped.tsv") {
      my @dl = map { chomp; [split /\t/] } <$dv>;
      my $own = 0; if (open my $ow, '<', "$d/$l/own.txt") { $own++ while <$ow> }
      my @do = grep { $_->[2] == 0 } @dl;
      printf "Modules dropped from the variant (library's own): %d direct+importers, %d selected remain.\n", scalar(@do), $own;
      print "- $_->[0] ($_->[1])\n" for @do; print "\n";
    }
  }
  my @bad = grep { $_->{status} ne 'OK' && $_->{reason} ne '' } @{$rows{$l}};
  if (@bad) { print "First errors / reasons:\n\n"; print "- $_->{checker}$sfx -j$_->{jobs} $_->{status}: $_->{reason}\n" for @bad; print "\n"; }
}
