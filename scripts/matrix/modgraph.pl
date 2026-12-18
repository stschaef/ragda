#!/usr/bin/env perl
# modgraph.pl <lib-root> [<dep-root>...]
#
# The module import graph of an Agda library and of the parts of its
# dependencies that it reaches, in dependency order.
#
# Every root is a directory holding one `.agda-lib` file; its `include:` dirs
# are where its modules live (Agda.Interaction.Library.Parse).  A module is a
# file under an include dir with one of the source extensions upstream accepts
# (Agda.Syntax.Parser.Literate / Agda.Interaction.FindFile: .agda, .lagda,
# .lagda.tex, .lagda.md, .lagda.rst, .lagda.org, .lagda.typ, .lagda.tree,
# .lagda.forester); its name is its path below the include dir.
#
# Imports are read from the CODE of each file only (literate prose dropped the
# way the literate parser drops it), with comments removed.  The graph only
# orders the runs and attributes cascades: a missed edge makes a module check
# its import itself (both checkers do that), it does not change a verdict.
#
# Output (stdout), one line per module, dependency order (imports first):
#   M<TAB>module<TAB>relpath-from-its-root<TAB>root-index<TAB>imports(space-sep)
# root-index 0 = the library itself; >0 = a dependency (only modules the
# library reaches are listed).  Iterative throughout (no recursion).
use strict; use warnings;
use File::Find;
binmode STDOUT, ':encoding(UTF-8)';

my @roots = @ARGV or die "usage: modgraph.pl <lib-root> [<dep-root>...]\n";
my @exts = qw(.lagda.forester .lagda.tree .lagda.typ .lagda.org .lagda.rst
              .lagda.md .lagda.tex .lagda .agda);

my (%file, %rel, %rootix, %imports);
for my $ri (0 .. $#roots) {
  my $root = $roots[$ri];
  opendir my $d, $root or die "$root: $!";
  my @libs = grep { /\.agda-lib$/ } readdir $d; closedir $d;
  die "$root: expected exactly one .agda-lib, found @libs\n" unless @libs == 1;
  open my $lf, '<:encoding(UTF-8)', "$root/$libs[0]" or die;
  my $txt = do { local $/; <$lf> }; close $lf;
  $txt =~ s/--[^\n]*//g;
  # `include:` field: the field's value runs until the next `name:` line.
  my @inc;
  if ($txt =~ /^include\s*:(.*?)(?=^\S[^\n]*:|\z)/ms) { @inc = split ' ', $1; }
  @inc = ('.') unless @inc;
  for my $inc (@inc) {
    my $base = "$root/$inc"; $base =~ s{/+$}{}; $base =~ s{/\./}{/}g; $base =~ s{/\.$}{};
    next unless -d $base;
    find({ no_chdir => 1, wanted => sub {
      return unless -f $_;
      my $p = $File::Find::name;
      return if $p =~ m{/_build/};
      my ($ext) = grep { substr($p, -length $_) eq $_ } @exts;
      return unless $ext;
      my $r = substr($p, length($base) + 1);
      my $m = substr($r, 0, length($r) - length($ext));
      return if $m =~ /[.]/;                # dotted file names are not modules
      $m =~ s{/}{.}g;
      return if exists $file{$m};           # first include root wins
      $file{$m} = $p; $rootix{$m} = $ri;
      (my $rr = $p) =~ s{^\Q$root\E/}{}; $rel{$m} = $rr;
    } }, -l $base ? "$base/" : $base);    # File::Find does not descend into a symlinked start dir
  }
}

sub code_of {
  my ($path) = @_;
  open my $f, '<:encoding(UTF-8)', $path or return '';
  my $t = do { local $/; <$f> }; close $f;
  my $code = '';
  if ($path =~ /\.agda$/) { $code = $t; }
  elsif ($path =~ /\.lagda(\.tex)?$/) {
    # An unclosed code block runs to the end of the file (Literate.hs).
    while ($t =~ /\\begin\{code\}(?:\[[^\]]*\])?(.*?)(?:\\end\{code\}|\z)/gs) { $code .= "$1\n"; }
  } elsif ($path =~ /\.lagda\.md$/) {
    while ($t =~ /^```(?:agda)?[ \t]*\n(.*?)^```/gms) { $code .= "$1\n"; }
  } elsif ($path =~ /\.lagda\.org$/) {
    while ($t =~ /^#\+begin_src agda2[^\n]*\n(.*?)^#\+end_src/gmsi) { $code .= "$1\n"; }
  } elsif ($path =~ /\.lagda\.typ$/) {
    while ($t =~ /^```agda[ \t]*\n(.*?)^```/gms) { $code .= "$1\n"; }
  } elsif ($path =~ /\.lagda\.rst$/) {
    while ($t =~ /::[ \t]*\n((?:[ \t]*\n|[ \t]+[^\n]*\n)+)/gs) { $code .= "$1\n"; }
  } else {                                  # tree/forester: \agda{...}
    while ($t =~ /\\agda\{(.*?)\n\}/gs) { $code .= "$1\n"; }
  }
  # Comments: block comments (nested, iteratively), then line comments.
  # Inside a block comment only `{-` and `-}` mean anything: a `--` there is
  # not a line comment, so the `--}` that closes a `{-- ... --}` block closes
  # it (read as a line comment it swallowed the `}`, the rest of the file
  # stayed "inside the comment", and the module got no imports).
  my $out = ''; my $depth = 0;
  pos($code) = 0;
  while (pos($code) < length $code) {
    my $ok = $depth
      ? scalar($code =~ /\G(\{-|-\}|[^{\-]+|.)/gcs)
      : scalar($code =~ /\G(\{-|-\}|--+(?=[\s{}()]|$)[^\n]*|[^{}\-]+|.)/gcs);
    last unless $ok;
    my $tok = $1;
    if ($tok eq '{-') { $depth++; next; }
    if ($tok eq '-}') { $depth-- if $depth; next; }
    next if $depth;
    next if $tok =~ /^--/;
    $out .= $tok;
  }
  return $out;
}

# Reachability from the library's own modules, worklist style.
my @work = sort grep { $rootix{$_} == 0 } keys %file;
my %seen = map { $_ => 1 } @work;
while (defined(my $m = shift @work)) {
  my $c = code_of($file{$m});
  my %imp;
  while ($c =~ /(?:^|[\s;{(])import\s+([^\s;(){}]+)/g) {
    my $i = $1;
    $imp{$i} = 1 if exists $file{$i} && $i ne $m;
  }
  $imports{$m} = [sort keys %imp];
  for my $i (@{$imports{$m}}) { push @work, $i unless $seen{$i}++; }
}

# Kahn's algorithm, ties by (root-index, name) so the library's dependencies
# come first where the order is free.
my (%indeg, %rdeps);
for my $m (keys %imports) {
  $indeg{$m} //= 0;
  for my $i (@{$imports{$m}}) { $indeg{$m}++; push @{$rdeps{$i}}, $m; }
}
my $key = sub { sprintf "%03d %s", $rootix{$_[0]}, $_[0] };
my @ready = sort { $key->($a) cmp $key->($b) } grep { !$indeg{$_} } keys %indeg;
my @order;
while (@ready) {
  my $m = shift @ready; push @order, $m;
  my @new;
  for my $r (@{$rdeps{$m} // []}) { push @new, $r unless --$indeg{$r}; }
  if (@new) { @ready = sort { $key->($a) cmp $key->($b) } (@ready, @new); }
}
my %done = map { $_ => 1 } @order;
my @cyc = sort grep { !$done{$_} } keys %indeg;
print STDERR "modgraph: import cycle among ", scalar(@cyc), " modules (appended)\n" if @cyc;
for my $m (@order, @cyc) {
  print join("\t", 'M', $m, $rel{$m}, $rootix{$m}, join(' ', @{$imports{$m}})), "\n";
}
