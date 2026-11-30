#!/usr/bin/env perl
# Interface-content check through a checker's own reader (no decoders for the
# binary formats).  The interaction command Cmd_show_module_contents_toplevel
# lists a module's exported names and types; a file that imports every module
# whose interface exists is loaded once, so each import is READ from its
# interface (up to date: not rechecked) and then asked for its contents.
#
#   content.pl dump <bin> <cwd> <include-dir> <modules-file> <outprefix>
#       run from <cwd> (the library root), AGDA_DIR set by the caller.
#       writes <outprefix>.tsv   module n_names names_hash strict_hash norm_hash
#              <outprefix>.txt   "=== Module" + the unescaped contents text
#       prints OK <n> or an error line.
#   content.pl compare <ref.tsv> <this.tsv>
#       prints  strict=a/n norm=b/n names=c/n missing=k extra=m
#       (n = modules in ref; strict: whole text equal modulo whitespace; norm:
#        also Type read as Set, which is how Mikan prints Agda's Set; names:
#        the set of exported names equal).
#
# Fixity is not part of the command's output; see the harness notes.
use strict; use warnings; use utf8;
use Digest::MD5 qw(md5_hex); use Encode qw(encode_utf8);
sub h { md5_hex(encode_utf8($_[0])) }
binmode STDOUT, ':encoding(UTF-8)'; binmode STDERR, ':encoding(UTF-8)';
my $cmd = shift @ARGV // '';

sub unescape { my $s = shift; $s =~ s/\\(.)/$1 eq 'n' ? "\n" : $1/gse; $s }
sub collapse { my $s = shift; $s =~ s/\s+/ /g; $s =~ s/^ //; $s =~ s/ $//; $s }

if ($cmd eq 'dump') {
  my ($bin, $cwd, $inc, $modf, $out) = @ARGV;
  my @mods; { open my $f, '<:encoding(UTF-8)', $modf or die; while (<$f>) { chomp; push @mods, $_ if length } }
  chdir $cwd or die "$cwd: $!";
  my $file = "$cwd/$inc/MatrixContents.agda"; $file =~ s{/\./}{/}g;
  { open my $f, '>:encoding(UTF-8)', $file or die "$file: $!";
    # the same infective OPTIONS pragma as MatrixAll (matrix.sh wrote it from the modules)
    if (open my $a, '<:encoding(UTF-8)', "$cwd/$inc/MatrixAll.agda") { my $l = <$a>; print $f $l if defined $l && $l =~ /^\{-# OPTIONS/; }
    print $f "module MatrixContents where\n"; print $f "import $mods[$_] as MC$_\n" for 0 .. $#mods; }
  my $cf = "$out.cmds";
  { open my $f, '>:encoding(UTF-8)', $cf or die;
    print $f qq{IOTCM "$file" None Indirect (Cmd_load "$file" [])\n};
    print $f qq{IOTCM "$file" None Indirect (Cmd_show_module_contents_toplevel AsIs "MC$_")\n} for 0 .. $#mods; }
  my $raw = "$out.raw";
  system("$bin --interaction < '$cf' > '$raw' 2> '$out.err'");
  unlink $file;
  open my $r, '<:encoding(UTF-8)', $raw or die; local $/; my $all = <$r>; close $r;
  my @ch = split /Agda2> /, $all, -1;
  # [0] before the first prompt, [1] the load's answer, [2..] one per module, [-1] after the last prompt
  my $got = @ch - 3;
  if ($got < @mods) {
    my ($err) = $ch[1] =~ /\*Error\*"\s*"((?>[^"\\]++|\\.)*+)"/s;
    $err = unescape($err // substr($ch[1] // '', 0, 300)); $err =~ s/\s+/ /g;
    print "FAIL load: ", substr($err, 0, 300), "\n"; exit 1;
  }
  open my $t, '>:encoding(UTF-8)', "$out.tsv" or die;
  open my $x, '>:encoding(UTF-8)', "$out.txt" or die;
  for my $i (0 .. $#mods) {
    my $c = $ch[2 + $i];
    my ($s) = $c =~ /\(agda2-info-action "\*Module contents\*" "((?>[^"\\]++|\\.)*+)"/s;
    my $m = $mods[$i];
    if (!defined $s) { my $tag = $c =~ /not implemented|unimplemented|refus/i ? "REFUSED" : "ERROR"; print $t "$m\t-1\t$tag\t$tag\t$tag\n"; print $x "=== $m\n$tag ", substr($c, 0, 400), "\n"; next; }
    $s = unescape($s);
    my @names; my $in = 0;
    for my $l (split /\n/, $s) {
      if ($l =~ /^Names/) { $in = 1; next } if ($l =~ /^Modules/) { $in = 0; next }
      push @names, $1 if $in && $l =~ /^  (\S.*?)\s+:\s/;
    }
    my $strict = collapse($s);
    (my $norm = $strict) =~ s/(?<![\w.'])Type(?=[\s₀-₉ω)]|$)/Set/g;
    print $t join("\t", $m, scalar(@names), h(join("\n", sort @names)), h($strict), h($norm)), "\n";
    print $x "=== $m\n$s\n";
  }
  print "OK ", scalar(@mods), "\n";
} elsif ($cmd eq 'compare') {
  my ($rf, $tf) = @ARGV;
  my (%r, %t);
  for ([$rf, \%r], [$tf, \%t]) { my ($f, $h) = @$_; open my $fh, '<:encoding(UTF-8)', $f or do { print "NO-REFERENCE\n"; exit 0 };
    while (<$fh>) { chomp; my @c = split /\t/; $h->{$c[0]} = \@c } }
  my ($s, $n, $nm, $miss, $extra) = (0, 0, 0, 0, 0);
  for my $m (keys %r) {
    if (!exists $t{$m}) { $miss++; next }
    $s++  if $r{$m}[3] eq $t{$m}[3] && $r{$m}[3] !~ /^(?:ERROR|REFUSED)$/;
    $n++  if $r{$m}[4] eq $t{$m}[4] && $r{$m}[4] !~ /^(?:ERROR|REFUSED)$/;
    $nm++ if $r{$m}[2] eq $t{$m}[2] && $r{$m}[2] !~ /^(?:ERROR|REFUSED)$/;
  }
  my $refused = grep { $t{$_}[2] eq "REFUSED" } keys %t;
  $extra = grep { !exists $r{$_} } keys %t;
  printf "strict=%d/%d norm=%d/%d names=%d/%d missing=%d extra=%d refused=%d\n", $s, scalar(keys %r), $n, scalar(keys %r), $nm, scalar(keys %r), $miss, $extra, $refused;
} else { die "usage: content.pl dump|compare ...\n" }
