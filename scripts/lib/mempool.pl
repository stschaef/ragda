#!/usr/bin/env perl
# A job pool with memory-aware admission, and optionally a dependency DAG.
# Used by scripts/gate.sh (the oracles), scripts/sweep-parallel.sh (the
# cases) and scripts/codebase-compare/run.sh (one job per module).
#
#   mempool.pl [options] -- <cmd> [<args>...]  < jobs
#
# One job per input line, five tab-separated fields:
#
#   <id> <est_kb> <weight> <deps> <payload>
#
# and the job runs `<cmd> <args>... <payload>`, stdin /dev/null, with
# MEMPOOL_ID=<id> and MEMPOOL_UNIT=<unit> in its environment.  A job that
# starts systemd scopes names them --unit=<unit>[-<suffix>] (any suffix): the
# pool reads those scopes' memory (below).  <deps> is a space-separated list
# of job ids, or "-"; a job starts only after every dep that is in the input
# has finished (whatever its exit code: what a failed dep means is the job's
# business).  Deps not in the input count as finished.  <weight> is only used
# with --dag (critical-path priority); otherwise jobs start in input order.
#
# Admission.  Every poll the pool reads ragda.slice's memory.stat and
# /proc/meminfo, and for each running job its scopes' anon memory.  It starts
# the next job J (est E_J = <est_kb>, raised by --dep-factor) only if
#
#   running < -j
#   used + pending + E_J <= --budget        (unless nothing is running)
#   used + pending + E_J <= slice memory.max - 1G
#   MemAvailable - pending - E_J >= --floor
#
# where used = the slice's anon+shmem+kernel memory (its page cache is
# reclaimable and not counted: memory.current counts it), i.e. ALL agents'
# jobs in the slice, not only this pool's, and pending = sum over running jobs
# of max(0, E - its scopes' current anon): the growth still to come if each
# job reaches its estimate.  Jobs are started strictly in priority order (no
# backfill), so a large job is never starved by small ones.
#
# Options (SIZE: bytes with K/M/G suffix):
#   -j N             most jobs at once (default: number of CPUs - 2)
#   --budget SIZE    slice used-memory ceiling for admissions (default 14G;
#                    MEMPOOL_BUDGET)
#   --floor SIZE     MemAvailable to keep free (default 4G; MEMPOOL_FLOOR)
#   --default-est SIZE  est for a line whose <est_kb> is 0 or empty (512M)
#   --dep-factor F   est = max(<est_kb>, F x the largest peak among its deps)
#   --max-est SIZE   clamp every est (e.g. the per-job MemoryMax)
#   --dag            priority = longest weighted path to a sink
#   --peaks FILE     write <id> <peak_anon_kb> <wall_ms> <exit> per job
#   --quiet          no progress/wait messages on stderr
#
# Exit 0 when every job ran (each job's own exit code is in --peaks), 2 on a
# usage error, 3 on a dependency cycle.
use strict;
use warnings;
use POSIX qw(:sys_wait_h);
use Time::HiRes qw(time sleep);

sub size {
    my ($s) = @_;
    $s =~ /^(\d+(?:\.\d+)?)([KMGT]?)i?B?$/i or die "mempool: bad size $s\n";
    my %m = ('' => 1, K => 1 << 10, M => 1 << 20, G => 1 << 30, T => 1 << 40);
    return int($1 * $m{uc $2});
}

my $ncpu = 0;
if (open my $c, '<', '/proc/cpuinfo') { $ncpu = grep { /^processor\s*:/ } <$c>; }
my %o = (
    j => ($ncpu > 3 ? $ncpu - 2 : 1),
    budget => size($ENV{MEMPOOL_BUDGET} // '14G'),
    floor => size($ENV{MEMPOOL_FLOOR} // '4G'),
    est => size('512M'), dep => 0, max => 0, dag => 0, peaks => '', quiet => 0,
);
my @cmd;
while (@ARGV) {
    my $a = shift @ARGV;
    if    ($a eq '--')            { @cmd = @ARGV; last }
    elsif ($a eq '-j')            { $o{j} = shift @ARGV }
    elsif ($a eq '--budget')      { $o{budget} = size(shift @ARGV) }
    elsif ($a eq '--floor')       { $o{floor} = size(shift @ARGV) }
    elsif ($a eq '--default-est') { $o{est} = size(shift @ARGV) }
    elsif ($a eq '--dep-factor')  { $o{dep} = shift @ARGV }
    elsif ($a eq '--max-est')     { $o{max} = size(shift @ARGV) }
    elsif ($a eq '--dag')         { $o{dag} = 1 }
    elsif ($a eq '--peaks')       { $o{peaks} = shift @ARGV }
    elsif ($a eq '--quiet')       { $o{quiet} = 1 }
    else { die "mempool: unknown option $a\n" }
}
@cmd or die "usage: mempool.pl [options] -- cmd [args...] < jobs\n";
$o{j} = 1 if $o{j} < 1;

my $uid = $<;
my $slice = $ENV{MEMPOOL_SLICE_DIR}
    // "/sys/fs/cgroup/user.slice/user-$uid.slice/user\@$uid.service/ragda.slice";

# ---- jobs ------------------------------------------------------------------
my (@ids, %job);
while (my $l = <STDIN>) {
    chomp $l;
    next if $l eq '';
    my ($id, $est, $w, $deps, $payload) = split /\t/, $l, 5;
    defined $payload or die "mempool: need 5 tab-separated fields: $l\n";
    die "mempool: duplicate id $id\n" if $job{$id};
    $est = ($est && $est > 0) ? $est * 1024 : $o{est};
    my @d = ($deps eq '-' || $deps eq '') ? () : split ' ', $deps;
    $job{$id} = { id => $id, est => $est, w => ($w || 1), deps => \@d,
                  payload => $payload, idx => scalar @ids, state => 'wait' };
    push @ids, $id;
}
for my $id (@ids) {   # deps outside the input are finished; drop them
    my $j = $job{$id};
    my %seen;
    $j->{deps} = [ grep { $job{$_} && $_ ne $id && !$seen{$_}++ } @{ $j->{deps} } ];
    push @{ $job{$_}{rdeps} }, $id for @{ $j->{deps} };
    $j->{left} = scalar @{ $j->{deps} };
}
# Priority: input order, or with --dag the longest weighted path to a sink
# (Kahn's order reversed; no recursion).
{
    my @q = grep { $job{$_}{left} == 0 } @ids;
    my %left = map { $_ => $job{$_}{left} } @ids;
    my @topo;
    while (@q) {
        my $id = shift @q; push @topo, $id;
        for my $r (@{ $job{$id}{rdeps} || [] }) { push @q, $r if --$left{$r} == 0 }
    }
    if (@topo != @ids) {
        my @cyc = grep { $left{$_} > 0 } @ids;
        print STDERR "mempool: dependency cycle among: @cyc[0 .. ($#cyc < 9 ? $#cyc : 9)]\n";
        exit 3;
    }
    for my $id (reverse @topo) {
        my $j = $job{$id};
        my $m = 0;
        for my $r (@{ $j->{rdeps} || [] }) { $m = $job{$r}{prio} if $job{$r}{prio} > $m }
        $j->{prio} = $o{dag} ? $j->{w} + $m : -$j->{idx};
    }
}

# ---- memory ------------------------------------------------------------------
sub stat_of {   # memory.stat of a cgroup dir -> hashref (or undef)
    my ($dir) = @_;
    open my $f, '<', "$dir/memory.stat" or return undef;
    my %s;
    while (<$f>) { my ($k, $v) = split; $s{$k} = $v }
    return \%s;
}
sub avail {
    open my $f, '<', '/proc/meminfo' or return 0;
    while (<$f>) { return $1 * 1024 if /^MemAvailable:\s+(\d+)/ }
    return 0;
}
my $slice_max = do {
    my $v = 0;
    if (open my $f, '<', "$slice/memory.max") { $v = <$f>; chomp $v; $v = 0 if $v eq 'max' }
    $v || size('18G');
};
sub slice_used {
    my $s = stat_of($slice) or return 0;
    return ($s->{anon} // 0) + ($s->{shmem} // 0) + ($s->{kernel} // 0);
}
sub unit_anon {   # anon bytes in the job's scopes (unit, unit-*)
    my ($u) = @_;
    my $t = 0;
    for my $d (glob("$slice/$u.scope $slice/$u-*.scope")) {
        my $s = stat_of($d) or next;
        $t += ($s->{anon} // 0) + ($s->{shmem} // 0);
    }
    return $t;
}

# ---- run ---------------------------------------------------------------------
my $seq = 0;
my %running;   # pid -> id
my (@ready, $done, $last_msg);
$done = 0; $last_msg = 0;
my $t_start = time;
my $peaks_fh;
if ($o{peaks}) { open $peaks_fh, '>', $o{peaks} or die "mempool: $o{peaks}: $!\n"; }
@ready = grep { $job{$_}{left} == 0 } @ids;

sub est_of {
    my ($j) = @_;
    my $e = $j->{est};
    if ($o{dep}) {
        for my $d (@{ $j->{deps} }) {
            my $p = $job{$d}{peak} // 0;
            $e = int($o{dep} * $p) if $o{dep} * $p > $e;
        }
    }
    $e = $o{max} if $o{max} && $e > $o{max};
    return $e;
}

sub start {
    my ($id) = @_;
    my $j = $job{$id};
    $j->{unit} = sprintf 'mp%d-%d', $$, $seq++;
    $j->{t0} = time; $j->{peak} = 0; $j->{state} = 'run';
    my $pid = fork;
    die "mempool: fork: $!\n" unless defined $pid;
    if ($pid == 0) {
        open STDIN, '<', '/dev/null';
        $ENV{MEMPOOL_ID} = $id;
        $ENV{MEMPOOL_UNIT} = $j->{unit};
        { no warnings 'exec'; exec @cmd, $j->{payload}; }
        print STDERR "mempool: exec $cmd[0]: $!\n";
        POSIX::_exit(127);
    }
    $running{$pid} = $id;
}

sub finish {
    my ($pid, $status) = @_;
    my $id = delete $running{$pid};
    my $j = $job{$id};
    $j->{state} = 'done';
    my $rc = WIFEXITED($status) ? WEXITSTATUS($status) : 128 + WTERMSIG($status);
    printf $peaks_fh "%s\t%d\t%d\t%d\n", $id, $j->{peak} / 1024, (time - $j->{t0}) * 1000, $rc
        if $peaks_fh;
    $done++;
    for my $r (@{ $j->{rdeps} || [] }) { push @ready, $r if --$job{$r}{left} == 0 }
}

my $n = @ids;
while ($done < $n) {
    # Reap.
    while ((my $pid = waitpid(-1, WNOHANG)) > 0) { finish($pid, $?) if $running{$pid} }
    # Sample the running jobs' memory (peak = largest sample).
    my $pending = 0;
    for my $id (values %running) {
        my $j = $job{$id};
        my $a = unit_anon($j->{unit});
        $j->{peak} = $a if $a > $j->{peak};
        my $g = $j->{cur_est} - $a;
        $pending += $g if $g > 0;
    }
    # Admit, highest priority first, no backfill.
    my $started = 0;
    while (@ready && keys(%running) < $o{j}) {
        @ready = sort { $job{$b}{prio} <=> $job{$a}{prio} } @ready;
        my $j = $job{ $ready[0] };
        my $e = est_of($j);
        my $used = slice_used();
        my $av = avail();
        my $nrun = keys %running;
        my $ok = $used + $pending + $e <= $slice_max - size('1G')
              && $av - $pending - $e >= $o{floor}
              && ($nrun == 0 || $used + $pending + $e <= $o{budget});
        if (!$ok) {
            if (!$o{quiet} && time - $last_msg > 60) {
                printf STDERR "mempool: waiting for memory: %d running, next %s est %dM; slice used %dM + pending %dM (budget %dM), avail %dM (floor %dM)\n",
                    $nrun, $j->{id}, $e >> 20, $used >> 20, $pending >> 20, $o{budget} >> 20, $av >> 20, $o{floor} >> 20;
                $last_msg = time;
            }
            last;
        }
        shift @ready;
        $j->{cur_est} = $e;
        start($j->{id});
        $pending += $e;
        $started++;
    }
    if (!%running && !@ready && $done < $n) {
        print STDERR "mempool: internal error: nothing runnable, $done/$n done\n";
        exit 3;
    }
    sleep($started ? 0.01 : 0.05) if $done < $n;
}
close $peaks_fh if $peaks_fh;
printf STDERR "mempool: %d jobs in %.1fs\n", $n, time - $t_start unless $o{quiet};
exit 0;
