#!/usr/bin/env perl
# prefix-bisect.pl <peelroot> <Module> <error-regex>
# Finds the shortest prefix (cut at column-0 lines) of the module that still
# produces output matching error-regex. Temporarily rewrites the file in the
# peel copy; restores it at the end.
use strict; use warnings;
my ($root, $mod, $re) = @ARGV;
(my $rel = $mod) =~ s{\.}{/}g; my $f = "$root/$rel.agda";
open my $fh, '<', $f or die "$f: $!"; my @l = <$fh>; close $fh;
my $orig = join '', @l;
my @cuts = grep { $l[$_] =~ /^[^\s-]/ && $l[$_] !~ /^(module|open|import|\{-#)/ } 0..$#l;
push @cuts, scalar @l;
use FindBin; my $C = $FindBin::Bin; my $tmp = $ENV{TMPDIR} // '/tmp';
sub run_prefix {
  my ($n) = @_;
  open my $o, '>', $f or die; print $o join('', @l[0..$n-1]); close $o;
  my $r = `bash $C/run1.sh $f $tmp/census-bisect.out $root`;
  my $out = do { local $/; open my $i, '<', "$tmp/census-bisect.out"; <$i> };
  return ($out =~ /$re/) ? 1 : 0;
}
my ($lo, $hi) = (0, $#cuts);   # cuts[hi] reproduces (full file)
eval {
  while ($hi - $lo > 1) {
    my $mid = int(($lo + $hi) / 2);
    if (run_prefix($cuts[$mid])) { $hi = $mid } else { $lo = $mid }
  }
};
open my $o, '>', $f or die; print $o $orig; close $o;
die $@ if $@;
my ($a, $b) = ($cuts[$lo], $cuts[$hi]);
print "error appears between lines ", $a+1, " and $b of $f:\n";
print @l[$a..$b-1];
