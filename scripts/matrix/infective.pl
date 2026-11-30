#!/usr/bin/env perl
# infective.pl <graph.tsv> <src-dir> <modules-file> [<checker>]
# The infective options (Agda.Interaction.Options.Base.infectiveCoinfectiveOptions:
# a module using one of them may only be imported by modules that use it too)
# used by the listed modules, as OPTIONS pragmas in their files or as `flags:`
# of the .agda-lib of the root they live in.  matrix.sh puts exactly these in
# the generated MatrixAll/MatrixDeps modules, so that importing the library's
# modules is not itself rejected (InfectiveImport).  Prints the flags, space
# separated (empty if none).  Coinfective ones (--safe, --without-K, ...) are
# not needed: the importing module may leave them off.
use strict; use warnings;
my ($g, $src, $mf, $ck) = @ARGV;
# Mikan has removed these (OptionError); a helper module must not be what it rejects first.
my $removed = qr/^--(?:guarded|irrelevance|rewriting|local-rewriting|sized-types|flat-split|polarity|cohesion|erasure|erased-[a-z]+)$/;
my $inf = qr/^--(?:cubical(?:=\S+)?|guarded|irrelevance|prop|two-level|rewriting|local-rewriting|sized-types|guardedness|flat-split|polarity|cohesion|erasure|erased-matches|erased-funext|erased-propext|erased-quotients)$/;
my %want; { open my $f, '<:encoding(UTF-8)', $mf or die; while (<$f>) { chomp; $want{$_} = 1 } }
my (%seen, %roots);
open my $f, '<:encoding(UTF-8)', $g or die;
while (<$f>) {
  chomp; my @c = split /\t/, $_, -1; next unless $want{$c[1]};
  $roots{$c[3]} = 1;
  my $p = "$src/$c[3]/$c[2]";
  open my $h, '<:encoding(UTF-8)', $p or next; local $/; my $t = <$h>; close $h;
  while ($t =~ /\{-#\s*OPTIONS\s+(.*?)#-\}/gs) { $seen{$_} = 1 for grep { /$inf/ } split ' ', $1; }
}
for my $ri (keys %roots) {
  my ($lf) = glob("$src/$ri/*.agda-lib"); next unless $lf;
  open my $h, '<:encoding(UTF-8)', $lf or next; local $/; my $t = <$h>; close $h;
  $t =~ s/--[^\n]*//g if 0;   # `--` starts a flag here, not a comment
  if ($t =~ /^flags\s*:(.*?)(?=^\S[^\n]*:|\z)/ms) { $seen{$_} = 1 for grep { /$inf/ } split ' ', $1; }
}
print join(' ', grep { !($ck && $ck eq 'mikan' && /$removed/) } sort keys %seen), "\n";
