#!/usr/bin/env perl
# session.pl SCRIPT BIN ARGS...: one interaction session of BIN.  Each line of
# SCRIPT is sent to it and its responses are read to the end of the load (the
# goal list, or the status line after an error) before the next line; a line
# `!edit FILE TEXT...` appends TEXT to FILE instead, and `!cp FROM TO` copies
# FROM over TO.  The responses go to
# stdout.
use strict; use warnings;
use IPC::Open2;
my $script = shift @ARGV;
open(my $fh, '<', $script) or die "$script: $!";
my @lines = <$fh>;
close $fh;
my $pid = open2(my $out, my $in, @ARGV);
$| = 1;
local $SIG{ALRM} = sub { kill 'KILL', $pid; die "session.pl: timed out\n" };
alarm 300;
for my $l (@lines) {
  if ($l =~ /^!edit (\S+) (.*)$/) {
    open(my $f, '>>', $1) or die "$1: $!";
    print $f "$2\n";
    close $f;
    next;
  }
  if ($l =~ /^!cp (\S+) (\S+)$/) {
    my ($from, $to) = ($1, $2);
    open(my $f, '<', $from) or die "$from: $!";
    local $/; my $text = <$f>; close $f;
    open(my $g, '>', $to) or die "$to: $!";
    print $g $text; close $g;
    next;
  }
  print $in $l;
  $in->flush;
  my $err = 0;
  while (my $r = <$out>) {
    print $r;
    $err = 1 if $r =~ /"\*Error\*"/;
    last if $r =~ /agda2-goals-action/;
    last if $err && $r =~ /^(Agda2> )?\(agda2-status-action/;
  }
}
close $in;
while (my $r = <$out>) { print $r; }
waitpid $pid, 0;
