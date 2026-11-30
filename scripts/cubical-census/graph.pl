#!/usr/bin/env perl
# Import graph. usage: graph.pl ROOT [ROOT...] ; writes <cone_size>\t<module>\t<path>\t<cone space-separated>
use strict; use warnings; use File::Find;
my %imps; my %path;
for my $root (@ARGV) {
  find({ no_chdir => 1, wanted => sub {
    if (-d $_) { my $b = (split m{/}, $_)[-1];
      if ($_ ne $root && ($b =~ /^\./ || $b eq '_build' || $b eq 'result' || $b eq 'env')) { $File::Find::prune = 1; } return; }
    return unless /\.(agda|lagda\.md|lagda)$/;
    my $p = $_; (my $rel = $p) =~ s{^\Q$root\E/}{};
    $rel =~ s/\.(agda|lagda\.md|lagda)$//; $rel =~ s{/}{.}g;
    return if exists $path{$rel};
    open my $fh, '<:encoding(UTF-8)', $p or return; local $/; my $s = <$fh>; close $fh;
    $s =~ s/\{-(?!#).*?-\}//gs; $s =~ s/--.*//g;
    my %i; while ($s =~ /^\s*(?:open\s+)?import\s+([A-Za-z][\w.'\-]*)/mg) { $i{$1}=1 }
    $path{$rel} = $p; $imps{$rel} = [sort keys %i];
  }}, $root);
}
my %cone;
for my $m (keys %path) {
  next if $cone{$m};
  my @st = ([$m,0]);
  while (@st) {
    my ($x,$done) = @{pop @st};
    next if $cone{$x};
    my @d = grep { exists $path{$_} } @{$imps{$x}};
    if ($done) { my %s; for my $d (@d) { $s{$d}=1; $s{$_}=1 for keys %{$cone{$d}} } $cone{$x} = \%s; }
    else { push @st, [$x,1]; push @st, [$_,0] for grep { !$cone{$_} } @d; }
  }
}
for my $m (sort { scalar(keys %{$cone{$a}}) <=> scalar(keys %{$cone{$b}}) or $a cmp $b } keys %path) {
  print join("\t", scalar(keys %{$cone{$m}}), $m, $path{$m}, join(' ', sort keys %{$cone{$m}})), "\n";
}
