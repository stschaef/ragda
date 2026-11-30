#!/usr/bin/env perl
# ifaces.pl <checker> <workdir> <graph.tsv> <own-modules-file> [<ragda-iface-dir>]
# The interface files the checker wrote for the library's own modules
# (never the dependencies', never the Matrix*.agda helper modules).  Prints
#   module<TAB>bytes<TAB>files
# agda:  <workdir>/0/_build/2.9.0/agda/<path>.agdai
# mikan: <workdir>/0/_build/2.9.0/mikan/<path>.mki
# ragda: <iface-dir>/ragda-*/<Stem>-<hash>[.import].agdai (see below)
use strict; use warnings;
my ($ck, $wd, $g, $ownf, $idir, $snap) = @ARGV;
my %own; { open my $f, '<', $ownf or die; while (<$f>) { chomp; $own{$_} = 1 } }
my %rel;
{ open my $f, '<:encoding(UTF-8)', $g or die;
  while (<$f>) { chomp; my @c = split /\t/, $_, -1; $rel{$c[1]} = $c[2] if $own{$c[1]}; } }
my @exts = qw(.lagda.forester .lagda.tree .lagda.typ .lagda.org .lagda.rst .lagda.md .lagda.tex .lagda .agda);
my (%bytes, %files);
binmode STDOUT, ':encoding(UTF-8)';
if ($ck eq 'ragda') {
  # ragda names a file <file stem>-<hash of the source path string>[.import].agdai
  # (agda-driver interface_path: stem + hash_text(source path)).  The hash is a pure function of the path, so each
  # own module's file names are computed here (hash_bytes of agda-utils/src/hash.rs, transcribed) and looked up.
  # Files not accounted for that way and not in the dependency snapshot (<iface-dir>.deps) are reported as
  # "?unmapped:<file>" so a changed hash function shows up instead of silently losing bytes.
  require Math::BigInt; require Encode;
  my $MASK = Math::BigInt->new(2)->bpow(64)->bsub(1);
  my $FAC = Math::BigInt->new("11400714819323198549");
  my $S1 = Math::BigInt->from_hex("0x6a09e667f3bcc908"); my $S2 = Math::BigInt->from_hex("0xbb67ae8584caa73b");
  my $fm = sub { my $r = $_[0]->copy->bmul($_[1]); $r->copy->band($MASK)->bxor($r->copy->brsft(64)) };
  my $u64 = sub { Math::BigInt->new(unpack("Q<", $_[0])) };
  my $hash = sub {
    my $s = shift; my $len = length $s; my $h = $S1->copy->bxor($FAC); my $o = 0;
    while ($len - $o >= 16) { $h = $fm->($u64->(substr($s, $o, 8))->bxor($S2), $u64->(substr($s, $o + 8, 8))->bxor($h)); $o += 16 }
    if ($len - $o > 0) { my $t = substr($s, $o); $t .= "\0" x (16 - length $t);
      $h = $fm->($u64->(substr($t, 0, 8))->bxor($S2), $u64->(substr($t, 8, 8))->bxor($h)); }
    $h = $fm->($h->copy->bxor(Math::BigInt->new($len)), $S1); $h = $fm->($h, $S2);
    sprintf("%016s", substr($h->as_hex, 2));
  };
  my %by;   # "<stem>-<hash>" -> module
  for my $m (keys %rel) {
    my $path = "$wd/0/$rel{$m}"; $path =~ s{/\./}{/}g;
    (my $stem = $rel{$m}) =~ s{^.*/}{}; $stem =~ s/\.[^.]*$//;
    $by{"$stem-" . $hash->(Encode::encode_utf8($path))} = $m;
  }
  for my $p (glob("$idir/ragda-*/*")) {
    next unless $p =~ m{/([^/]+-[0-9a-f]{16})(?:\.import)?\.agdai$};
    my $key = $1; (my $base = $p) =~ s{^.*/(ragda-[^/]+/[^/]+)$}{$1};
    next if $snap && -e "$snap/$base";
    next if $key =~ /^Matrix(?:All|Deps|Contents)-/;
    my $m = $by{$key} // "?unmapped:$key";
    $bytes{$m} += -s $p; $files{$m}++;
  }
} else {
  my ($dir, $ext) = $ck eq 'agda' ? ('agda', '.agdai') : ('mikan', '.mki');
  for my $m (keys %rel) {
    my $r = $rel{$m};
    my ($e) = grep { substr($r, -length $_) eq $_ } @exts;
    $r = substr($r, 0, length($r) - length($e)) if $e;
    my $p = "$wd/0/_build/2.9.0/$dir/$r$ext";
    next unless -f $p;
    $bytes{$m} = -s $p; $files{$m} = 1;
  }
}
print "$_\t$bytes{$_}\t$files{$_}\n" for sort keys %bytes;
