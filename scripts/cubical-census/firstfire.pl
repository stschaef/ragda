#!/usr/bin/env perl
# firstfire.pl OUTDIR... : first-fire and cone-weighted blocker ranking from
# census.sh output directories (census.tsv plus <module>.out).
#
# * Each message is normalised (numbers, counts and the "; the N imported
#   module(s) contributed ..." tail removed) -- not dropped -- so a blocker
#   whose message has a variable tail is one bucket (the census tail trap).
# * FIRST-FIRE: every non-zero exit, by its own normalised first message.
# * CONE-WEIGHTED: for every non-accepted sample, the set of root blockers in
#   reach -- its own message unless that only reports a holey import cone,
#   plus the "first:" reason of every imported module the message lists as
#   having skipped declarations.  Cascade reasons (a name with no definition,
#   a module that could not be loaded) are kept but marked CASCADE.
use strict; use warnings;
sub norm {
  my $m = shift // '';
  $m =~ s/^ragda: //; $m =~ s/^unimplemented: typecheck: //;
  $m =~ s/ is not implemented.*$//;
  $m =~ s/;? *\(agda_tc::[^)]*\).*$//;
  $m =~ s/; the \d+ imported module.*$//;
  $m =~ s/; \d+ metavariable\(s\) still open.*$//;
  $m =~ s/the name \S+ is in scope but has no definition/the name _ is in scope but has no definition/;
  $m =~ s/\b\d+\b/N/g;
  $m =~ s/\s+/ /g; $m =~ s/^ //; $m =~ s/ $//;
  return substr($m, 0, 200);
}
sub cascade { my $r = shift; return $r =~ /has no definition in the signature|could not be loaded|but only because/ }
my (%ff, %cw, %exits, @rows);
for my $dir (@ARGV) {
  open my $t, '<:encoding(UTF-8)', "$dir/census.tsv" or die "$dir: $!";
  while (<$t>) {
    chomp; my @f = split /\t/, $_, -1; my ($m, $ec) = @f[0, 1];
    $exits{"$dir\t$ec"}++;
    next if $ec eq '0';
    my $out = do { local $/; open my $o, '<:encoding(UTF-8)', "$dir/$m.out" or die; <$o> } // '';
    my ($first) = grep { !/^ragda: -v/ } split /\n/, $out; $first //= '';
    my $own = norm($first);
    $own = "SIGNAL/timeout (exit $ec)" if $ec >= 128;
    $ff{$own}++;
    my %seen;
    my $holey = $own =~ /import cone with holes/;
    $seen{$own} = 1 unless $holey;
    if ($first =~ /has holes in it: (.*)$/) {
      for my $e (split /[;,] (?=[A-Z][\w.'\-]+ \(\d+ decl\(s\) skipped)/, $1) {
        next unless $e =~ /^(\S+) \(\d+ decl\(s\) skipped, first: (.*)\)\s*$/;
        my $r = norm($2); $r = "CASCADE: $r" if cascade($r);
        $seen{"$r  [via $1]"} = 1;
      }
    }
    $cw{$_}++ for keys %seen;
    push @rows, "$m\t$ec\t$own";
  }
  close $t;
}
print "EXITS\n"; print "  $_\t$exits{$_}\n" for sort keys %exits;
print "FIRST-FIRE (own first message, non-zero exits)\n";
print "  $ff{$_}\t$_\n" for sort { $ff{$b} <=> $ff{$a} || $a cmp $b } keys %ff;
print "CONE-WEIGHTED (samples each root blocker reaches)\n";
print "  $cw{$_}\t$_\n" for sort { $cw{$b} <=> $cw{$a} || $a cmp $b } keys %cw;
print "ROWS\n"; print "  $_\n" for @rows;
