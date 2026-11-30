#!/usr/bin/env perl
# Mechanical *false variants* of an Agda file that `agda` should reject.
#
#   perl mutate.pl IN.agda OUTDIR MAX
#
# Writes OUTDIR/<kind>-<n>/<basename of IN> for up to MAX variants and prints
# one line per variant: `<kind>-<n><TAB><one-line description>`.
#
# The kinds, in priority order (each contributes at most one variant before
# the next kind gets a turn, so a file with many equations does not use up the
# budget on one kind):
#
#   eqlit     a type signature `x : … ≡ RHS` whose definition is `… = refl`:
#             the last literal / Bool / zero on the RHS is changed (n -> n+1,
#             true <-> false, zero -> suc zero, "s" -> "s!", 'c' -> 'd').  The
#             `refl` must now fail.
#   loop      a top-level clause `f p… = body` (f has a signature, no absurd
#             pattern) becomes `f p… = f p…`: a non-decreasing self-call.
#   dropcl    the last of >= 2 consecutive single-line top-level clauses of one
#             function is deleted: a missing case.
#   hiding    the first `{x : T} →` in a top-level signature becomes
#             `(x : T) →`: every use site now passes the wrong hiding.
#   eqswap    eqlit's second candidate equation.
#   conswap   a nullary constructor in an `≡ … refl` RHS or a one-line clause
#             RHS replaced by a sibling constructor of the same data type.
#   ivswap    (cubical) one `i0` <-> `i1` in a top-level line.
#   opaqueleak `x = e` inside `abstract`/`opaque`, pinned `x ≡ e` outside.
#   negpos    `data D : Set` gains `bad-mut : (D → D) → D`.
#   bigcon    `data D : Set` gains `bad-big : Set → D`.
#   withswap  a `with`-pattern constructor `| c` replaced by a sibling.
#   copatswap two one-line copattern clauses `f .a = e₁` / `f .b = e₂` of one
#             definition exchange their bodies.
#   projpin   (pin budget) `R.f x ≡ᵐ c` for a closed `x : R`, a parameterless
#             local record, each candidate `c` of an enumerable field type.
#   instpin   (pin budget) the same through instance resolution:
#             `R.f (itⁱ {R}) ≡ᵐ c` when the file declares an instance of R.
#   pathpin   (pin budget, cubical) a closed `p : a ≡ b` with a ≠ b
#             syntactically: `p i0 ≡ b` and `p i1 ≡ a` by a constant path.
#   evalpin   (pin budget, EVALPIN_MAX) a closed term of a finite type —
#             `x`, or `f c₁ … cₙ` over enumerable argument types — pinned to
#             each constructor in turn; exactly one is true.  The only kind
#             that tests *evaluation*.
#
# MAX bounds the shape-changing kinds; evalpin is counted separately.
#
# The point is not that every variant is wrong — `agda` is the judge — but
# that each one is *likely* wrong and cheap to make.  Only `agda` non-zero and
# ragda exit 0 is a finding.
use strict;
use utf8;
use warnings;
use File::Path qw(make_path);

my ($in, $outdir, $max) = @ARGV;
die "usage: mutate.pl IN OUTDIR MAX\n" unless defined $max;
open my $fh, '<:encoding(UTF-8)', $in or die "$in: $!";
my @L = <$fh>;
close $fh;
binmode STDOUT, ':encoding(UTF-8)';
(my $base = $in) =~ s{.*/}{};

# Files that switch termination off get no loop variant: it would be
# legitimately accepted.
my $text = join '', @L;
my $noterm = $text =~ /NON_TERMINATING|TERMINATING|no-termination-check|NO_TERMINATION_CHECK/;

# A top-level signature line: `name : type` at column 0.
sub sig_name {
    my ($l) = @_;
    return $1 if $l =~ /^([^\s:;(){}.@"]+)\s+:\s/;
    return undef;
}

my %has_sig;
for my $l (@L) {
    my $n = sig_name($l);
    $has_sig{$n} = 1 if defined $n;
}

# --- eqlit / eqswap candidates ---------------------------------------------
my @eq;    # line indices of mutable equations
for my $i (0 .. $#L) {
    my $n = sig_name($L[$i]);
    next unless defined $n && $L[$i] =~ /≡/;
    # its definition: a later line starting with the name and ending in `= refl`
    my $ok = 0;
    for my $j ($i + 1 .. $#L) {
        if ($L[$j] =~ /^\Q$n\E(\s|$)/) {
            $ok = 1 if $L[$j] =~ /=\s*refl\s*$/;
            last;
        }
    }
    push @eq, $i if $ok;
}

sub mutate_rhs {
    my ($l) = @_;
    my ($lhs, $rhs) = $l =~ /^(.*≡)(.*)$/s or return undef;
    # Rightmost mutable token on the RHS.
    my @pats = (
        [qr/"([^"\\]*)"(?!.*")/s, sub { "\"$_[0]!\"" }],
        [qr/'(.)'(?!.*')/s, sub { my $c = $_[0]; $c = $c eq 'z' ? 'a' : chr(ord($c) + 1); "'$c'" }],
        [qr/\b(\d+)\b(?!.*\b\d+\b)/s, sub { $_[0] + 1 }],
        [qr/\btrue\b(?!.*\b(?:true|false)\b)/s, sub { 'false' }],
        [qr/\bfalse\b(?!.*\b(?:true|false)\b)/s, sub { 'true' }],
        [qr/\bzero\b(?!.*\bzero\b)/s, sub { '(suc zero)' }],
    );
    for my $p (@pats) {
        my ($re, $f) = @$p;
        if ($rhs =~ $re) {
            my $arg = $1;
            my $new = $f->($arg // '');
            (my $r2 = $rhs) =~ s/$re/$new/;
            next if $r2 eq $rhs;
            return $lhs . $r2;
        }
    }
    return undef;
}

my @eqv;
for my $i (@eq) {
    my $m = mutate_rhs($L[$i]);
    next unless defined $m;
    my @c = @L;
    $c[$i] = $m;
    chomp(my $d = $m);
    push @eqv, ["line " . ($i + 1) . ": $d", \@c];
}

# --- loop -------------------------------------------------------------------
my @loopv;
unless ($noterm) {
    my %loop_seen;
    for my $i (0 .. $#L) {
        my $l = $L[$i];
        next unless $l =~ /^([^\s:;(){}.@"=]+)((?:\s+[^\s=|]+)*)\s+=\s+\S/;
        my ($f, $args) = ($1, $2);
        next unless $has_sig{$f};
        next if $loop_seen{$f};
        next if $l =~ /\(\)|\bwith\b|\bwhere\b|\|/;
        next if $f =~ /^(module|open|import|data|record|postulate|infix[lr]?|private|abstract|instance|mutual|variable|pattern|syntax|field|macro|opaque)$/;
        # the clause must be a single line (next line not indented continuation)
        next if $i < $#L && $L[$i + 1] =~ /^\s+\S/;
        my $argtxt = $args;
        $argtxt =~ s/^\s+//;
        my $new = "$f" . ($argtxt ne '' ? " $argtxt" : '') . " = $f" . ($argtxt ne '' ? " $argtxt" : '') . "\n";
        # A pattern with a dot or a literal is still a pattern; a self-call on
        # the same arguments is non-decreasing whatever they are.
        my @c = @L;
        $c[$i] = $new;
        chomp(my $d = $new);
        push @loopv, ["line " . ($i + 1) . ": $d", \@c];
        $loop_seen{$f} = 1;
        last if @loopv >= 2;
    }
}

# --- dropcl -----------------------------------------------------------------
my @dropv;
for my $i (1 .. $#L) {
    my ($f) = $L[$i] =~ /^([^\s:;(){}.@"=]+)\s+\S.*=\s/;
    next unless defined $f && $has_sig{$f};
    my ($g) = $L[$i - 1] =~ /^([^\s:;(){}.@"=]+)\s+\S.*=\s/;
    next unless defined $g && $g eq $f;
    # the next line must not be another clause of f (we drop the *last* one)
    my ($h) = $i < $#L ? $L[$i + 1] =~ /^([^\s:;(){}.@"=]+)\s/ : (undef);
    next if defined $h && $h eq $f;
    next if $i < $#L && $L[$i + 1] =~ /^\s+\S/;
    next if $L[$i] =~ /\bwith\b|\bwhere\b/;
    my @c = @L;
    chomp(my $d = $L[$i]);
    $c[$i] = "\n";
    push @dropv, ["line " . ($i + 1) . " dropped: $d", \@c];
    last;
}

# --- hiding -----------------------------------------------------------------
my @hidv;
for my $i (0 .. $#L) {
    next unless defined sig_name($L[$i]);
    if ($L[$i] =~ /\{([^{}]+:[^{}]+)\}\s*(?:→|->)/) {
        my $inner = $1;
        my @c = @L;
        $c[$i] =~ s/\{\Q$inner\E\}(\s*(?:→|->))/($inner)$1/;
        next if $c[$i] eq $L[$i];
        chomp(my $d = $c[$i]);
        push @hidv, ["line " . ($i + 1) . ": $d", \@c];
        last;
    }
}

# --- data declarations: constructor groups ----------------------------------
# `data D … : … where` followed by indented `c₁ c₂ : T` lines.  Only nullary
# constructors (no arrow in T beyond the parameters' own) are swapped, so a
# swap stays well-typed and only a *pinned* value (an `≡ … refl`) can object.
my %sib;          # constructor -> [siblings]
my @plain_data;   # [line index, name, indent of first constructor, sort]
for my $i (0 .. $#L) {
    next unless $L[$i] =~ /^data\s+(\S+)(.*?):\s*(Set\S*)\s+where\s*$/;
    my ($d, $params, $sort) = ($1, $2, $3);
    my @nullary;
    my $ind;
    for my $j ($i + 1 .. $#L) {
        last unless $L[$j] =~ /^(\s+)(\S.*?)\s+:\s+(.*)$/;
        $ind //= $1;
        last if length($1) != length($ind);
        my ($names, $ty) = ($2, $3);
        if ($ty !~ /→|->|∀/) {
            push @nullary, split /\s+/, $names;
        }
    }
    push @plain_data, [$i, $d, $ind // '  ', $sort] if $params =~ /^\s*$/ && defined $ind;
    next if @nullary < 2;
    for my $c (@nullary) { $sib{$c} = [grep { $_ ne $c } @nullary] }
}
my @built = (['true', 'false'], ['false', 'true']);
for my $b (@built) { $sib{$b->[0]} //= [$b->[1]] }

# conswap: the rightmost known nullary constructor in an `≡ … refl` RHS, or in
# a single-line top-level clause RHS, replaced by a sibling.
sub conswap {
    my ($l, $from_col) = @_;
    my $head = substr($l, 0, $from_col);
    my $tail = substr($l, $from_col);
    my @toks = ($tail =~ /(?<![\w'.])([^\s(){};.@"]+)(?![\w'])/g);
    for my $t (reverse @toks) {
        next unless $sib{$t};
        my $new = $sib{$t}[0];
        (my $t2 = $tail) =~ s/^(.*)(?<![^\s(){};])\Q$t\E(?![^\s(){};])/$1$new/s or next;
        return $head . $t2 if $t2 ne $tail;
    }
    return undef;
}
my @conv;
for my $i (@eq) {
    my $idx = index($L[$i], '≡');
    my $m = conswap($L[$i], $idx);
    next unless defined $m;
    my @c = @L; $c[$i] = $m; chomp(my $d = $m);
    push @conv, ["line " . ($i + 1) . ": $d", \@c];
}
for my $i (0 .. $#L) {
    last if @conv >= 3;
    next unless $L[$i] =~ /^([^\s:;(){}.@"=]+)\s.*?\s=\s/;
    next unless $has_sig{$1};
    next if $i < $#L && $L[$i + 1] =~ /^\s+\S/;
    my $idx = index($L[$i], ' = ') + 3;
    my $m = conswap($L[$i], $idx);
    next unless defined $m;
    my @c = @L; $c[$i] = $m; chomp(my $d = $m);
    push @conv, ["line " . ($i + 1) . ": $d", \@c];
}

# negpos: `data D : Set where` gains `bad-mut : (D → D) → D`, a negative
# occurrence (unless positivity checking is off).
my @negv;
unless ($text =~ /NO_POSITIVITY_CHECK|no-positivity-check/) {
    for my $pd (@plain_data) {
        my ($i, $d, $ind) = @$pd;
        my @c = @L;
        splice @c, $i + 1, 0, "${ind}bad-mut : ($d → $d) → $d\n";
        push @negv, ["after line " . ($i + 1) . ": bad-mut : ($d → $d) → $d", \@c];
        last;
    }
}

# bigcon: `data D : Set where` gains `bad-big : Set → D`, a constructor that
# does not fit (unless --type-in-type, which is out of scope anyway).
my @bigv;
for my $pd (@plain_data) {
    my ($i, $d, $ind, $sort) = @$pd;
    next unless $sort eq 'Set';
    my @c = @L;
    splice @c, $i + 1, 0, "${ind}bad-big : Set → $d\n";
    push @bigv, ["after line " . ($i + 1) . ": bad-big : Set → $d", \@c];
    last;
}

# evalpin: *pin the value* of a definition the file already has.  For every
# closed `x : D`, or `f : D₁ → … → D` applied to every combination of
# constructors, where each D is a finite enumeration (a data type whose
# constructors are all nullary, or Bool), append
#
#     data _≡ᵐ_ {A : Set} (x : A) : A → Set where reflᵐ : x ≡ᵐ x
#     pinᵐ : TERM ≡ᵐ c
#     pinᵐ = reflᵐ
#
# once per constructor `c` of D.  Exactly one of those is true, so `agda`
# accepts one variant and rejects the rest: a wrong reduction (a case tree, a
# with-function, a copattern, a module-application copy, a cubical
# transport, …) shows up as ragda accepting a rejected one.  This is the
# kind that tests *evaluation*, which the shape-changing kinds above do not.
my %enum;    # type -> [constructors], all nullary
for my $i (0 .. $#L) {
    next unless $L[$i] =~ /^data\s+(\S+)\s*:\s*Set\s+where\s*$/;
    my $d = $1;
    my (@all, $ind, $bad);
    for my $j ($i + 1 .. $#L) {
        last unless $L[$j] =~ /^(\s+)(\S.*?)\s+:\s+(.*?)\s*$/;
        $ind //= $1;
        last if length($1) != length($ind);
        my ($names, $ty) = ($2, $3);
        $bad = 1 unless $ty eq $d;
        push @all, split /\s+/, $names;
    }
    $enum{$d} = [@all] if @all >= 2 && !$bad;
    # A local unary-numeral type (`zero : D`, `suc : D → D`, nothing else):
    # sampled as 0..3 in unary, like the builtin Nat below.
    my $blk = join '', @L[$i + 1 .. ($i + 3 > $#L ? $#L : $i + 3)];
    if ($blk =~ /^\s+(\w+)\s+:\s+\Q$d\E\s*$/m) {
        my $z = $1;
        if ($blk =~ /^\s+(\w+)\s+:\s+\Q$d\E\s*(?:→|->)\s*\Q$d\E\s*$/m) {
            my $s = $1;
            my @c = scalar(@all) == 2 ? ($z, "($s $z)", "($s ($s $z))", "($s ($s ($s $z)))") : ();
            $enum{$d} = [@c] if @c;
        }
    }
}
$enum{Bool} //= ['true', 'false'] if $text =~ /\bBool\b/ && $text =~ /\btrue\b/;
# Nat is not finite, but 0..3 as arguments and as candidate results is a
# fair sample: at most one candidate is right, and a value outside the range
# makes every candidate wrong, which is fine — agda then rejects them all.
$enum{Nat} //= [0, 1, 2, 3] if $text =~ /Agda\.Builtin\.Nat|Common\.Nat|Common\.Prelude/;

my @pinterms;    # [term, result type]
for my $i (0 .. $#L) {
    my $n = sig_name($L[$i]);
    next unless defined $n;
    next if $n =~ /^(data|record|module|open|import|postulate|field)$/;
    my ($ty) = $L[$i] =~ /^\S+\s+:\s+(.*?)\s*$/;
    next unless defined $ty;
    # the next non-blank line must not be an indented continuation
    next if $i < $#L && $L[$i + 1] =~ /^\s+\S/;
    # and the name must have a definition (a postulate's has none; a
    # `with` clause has its `=` on a later `...` line)
    next unless grep { /^\Q$n\E(\s|$)/ } @L[$i + 1 .. $#L];
    my @parts = split /\s*(?:→|->)\s*/, $ty;
    next unless @parts;
    next if grep { !exists $enum{$_} } @parts;
    my $res = pop @parts;
    my @args = ([]);
    for my $p (@parts) {
        @args = map { my $a = $_; map { [@$a, $_] } @{ $enum{$p} } } @args;
    }
    my $head = $n =~ /^_|_$/ || $n =~ /_/ ? $n : $n;
    # At most 3 argument tuples per function, spread over the enumeration so
    # a 3-argument function is not sampled only at `zero zero _`.
    my $step = @args > 3 ? int((@args + 2) / 3) : 1;
    for (my $k = 0; $k < @args; $k += $step) {
        push @pinterms, [join(' ', $head, @{ $args[$k] }), $res];
    }
    push @pinterms, [join(' ', $head, @{ $args[-1] }), $res] if $step > 1;
    last if @pinterms >= 8;
}
my @pinv;
my $preamble = "\ndata _≡ᵐ_ {A : Set} (x : A) : A → Set where\n  reflᵐ : x ≡ᵐ x\n";
for my $pt (@pinterms) {
    my ($t, $res) = @$pt;
    for my $c (@{ $enum{$res} }) {
        my @c = (@L, $preamble, "pinᵐ : $t ≡ᵐ $c\n", "pinᵐ = reflᵐ\n");
        push @pinv, ["append: pinᵐ : $t ≡ᵐ $c", \@c];
    }
}

# projpin / instpin: records.  A parameterless `record R : Set where` whose
# fields include ones of an enumerable type (`%enum`).  For each closed
# `x : R` with a definition (a record expression, a copattern definition, a
# module-application copy, an instance …), pin `R.f x ≡ᵐ c` for each
# candidate `c`.  If the file declares an instance of `R`, also pin
# `R.f (itⁱ {R}) ≡ᵐ c`, which goes through instance resolution.  Exactly one
# candidate per projection is true.
my %rec_fields;    # R -> [[field, type]]
for my $i (0 .. $#L) {
    next unless $L[$i] =~ /^record\s+(\S+)\s*:\s*Set\s+where\s*$/;
    my $r = $1;
    my $infield = 0;
    my ($ind, $find);
    for my $j ($i + 1 .. $#L) {
        my $l = $L[$j];
        last if $l =~ /^\S/;
        next if $l =~ /^\s*$/;
        my ($lead) = $l =~ /^(\s+)/;
        $ind //= $lead;
        if (length($lead) == length($ind)) {
            if ($l =~ /^\s+field\s+(\S+)\s+:\s+(.*?)\s*$/) {
                push @{ $rec_fields{$r} }, [$1, $2];
                $infield = 1; $find = undef; next;
            }
            if ($l =~ /^\s+field\s*$/) { $infield = 1; $find = undef; next }
            $infield = 0;
            next;
        }
        next unless $infield;
        $find //= $lead;
        next unless length($lead) == length($find);
        if ($l =~ /^\s+(\S+(?:\s+\S+)*?)\s+:\s+(.*?)\s*$/) {
            my ($names, $ty) = ($1, $2);
            push @{ $rec_fields{$r} }, [$_, $ty] for split /\s+/, $names;
        }
    }
}
my @projv;
my @instv;
my $inst_text = $text =~ /^instance\b/m;
for my $r (sort keys %rec_fields) {
    my @fs = grep { exists $enum{$_->[1]} } @{ $rec_fields{$r} };
    next unless @fs;
    my @xs;
    for my $i (0 .. $#L) {
        my $n = sig_name($L[$i]);
        next unless defined $n && $L[$i] =~ /^\S+\s+:\s+\Q$r\E\s*$/;
        next unless grep { /^\Q$n\E(\s|$)|^\S.*\s\Q$n\E\s*=|^\s*\Q$n\E\s+=/ } @L[$i + 1 .. $#L];
        push @xs, $n;
        last if @xs >= 2;
    }
    for my $x (@xs) {
        for my $f (@fs) {
            for my $c (@{ $enum{ $f->[1] } }) {
                my @c = (@L, $preamble, "pinᵐ : $r.$f->[0] $x ≡ᵐ $c\n", "pinᵐ = reflᵐ\n");
                push @projv, ["append: pinᵐ : $r.$f->[0] $x ≡ᵐ $c", \@c];
            }
        }
    }
    if ($inst_text && $text =~ /^\s+\S+\s+:\s+\Q$r\E\s*$/m) {
        for my $f (@fs) {
            for my $c (@{ $enum{ $f->[1] } }) {
                my @c = (@L, $preamble,
                    "itⁱ : {A : Set} ⦃ x : A ⦄ → A\nitⁱ ⦃ x ⦄ = x\n",
                    "pinⁱ : $r.$f->[0] (itⁱ {$r}) ≡ᵐ $c\n", "pinⁱ = reflᵐ\n");
                push @instv, ["append: pinⁱ : $r.$f->[0] (itⁱ {$r}) ≡ᵐ $c", \@c];
            }
        }
    }
}

# pathpin (cubical): a closed `p : a ≡ b` (the file's own `_≡_`, a path type
# under --cubical) pinned at its endpoints: `p i0` against `b` and `p i1`
# against `a` via a constant path `λ _ → …`, which checks only if the
# endpoint is *definitionally* that value.  Both are false unless a and b are
# definitionally equal, in which case agda accepts and so may ragda.
my @pathv;
if ($text =~ /--cubical|--erased-cubical/ && $text =~ /\bi0\b/) {
    for my $i (0 .. $#L) {
        last if @pathv >= 4;
        my $n = sig_name($L[$i]);
        next unless defined $n;
        next unless $L[$i] =~ /^\S+\s+:\s+(\S+)\s+≡\s+(\S+)\s*$/;
        my ($a, $b) = ($1, $2);
        next if $a eq $b;
        next unless grep { /^\Q$n\E(\s|$).*=/ } @L[$i + 1 .. $#L];
        for my $pin (["$n i0", $b], ["$n i1", $a]) {
            my ($t, $v) = @$pin;
            my @c = (@L, "\npinᵖ : $t ≡ $v\npinᵖ = λ _ → $v\n");
            push @pathv, ["append: pinᵖ : $t ≡ $v (constant path)", \@c];
        }
    }
}

# withswap: a `with` pattern `| c` on a clause line, `c` replaced by a
# sibling constructor.  copatswap: two single-line copattern clauses of one
# definition (`f .a = e₁`, `f .b = e₂`, or prefix `a f = e₁`) exchange their
# bodies.
my @withv;
for my $i (0 .. $#L) {
    last if @withv >= 2;
    next unless $L[$i] =~ /^\S.*\|\s*(\S+)\s*(?:\||=)/;
    my $m = conswap($L[$i], index($L[$i], '|'));
    next unless defined $m;
    my @c = @L; $c[$i] = $m; chomp(my $d = $m);
    push @withv, ["line " . ($i + 1) . ": $d", \@c];
}
my @copv;
for my $i (0 .. $#L - 1) {
    last if @copv >= 1;
    my ($f1, $p1, $e1) = $L[$i] =~ /^(\S+)\s+\.(\S+)\s+=\s+(.+?)\s*$/ or next;
    my ($f2, $p2, $e2) = $L[$i + 1] =~ /^(\S+)\s+\.(\S+)\s+=\s+(.+?)\s*$/ or next;
    next unless $f1 eq $f2 && $p1 ne $p2 && $e1 ne $e2;
    my @c = @L;
    $c[$i] = "$f1 .$p1 = $e2\n";
    $c[$i + 1] = "$f2 .$p2 = $e1\n";
    push @copv, ["lines " . ($i + 1) . "-" . ($i + 2) . ": swapped bodies of .$p1 and .$p2", \@c];
}

# ivswap (cubical): one `i0` <-> `i1` in a top-level clause or signature line.
# A path's endpoint or a partial element's face changes, and a boundary that
# held no longer does.
my @ivv;
if ($text =~ /--cubical|--erased-cubical/) {
    for my $i (0 .. $#L) {
        last if @ivv >= 2;
        next unless $L[$i] =~ /^\S/ && $L[$i] =~ /\bi[01]\b/;
        next if $L[$i] =~ /^(open|import|module|\{-#|--)/;
        my @c = @L;
        $c[$i] =~ s/\bi([01])\b/'i' . (1 - $1)/e;
        chomp(my $d = $c[$i]);
        push @ivv, ["line " . ($i + 1) . ": $d", \@c];
    }
}

# opaqueleak: a definition `x = e` (no arguments) inside an `abstract` or
# `opaque` block, pinned *outside* it as `x ≡ e`.  Outside the block `x` does
# not unfold, so `agda` rejects; a port that unfolds it anyway accepts.
my @opqv;
{
    my $in = 0;
    my %sig;
    for my $i (0 .. $#L) {
        my $l = $L[$i];
        if ($l =~ /^(abstract|opaque)\s*$/) { $in = 1; next }
        if ($l =~ /^\S/) { $in = 0; next }
        next unless $in;
        if ($l =~ /^\s+([^\s:;(){}.@"=]+)\s+:\s+(.*?)\s*$/) { $sig{$1} = 1; next }
        if ($l =~ /^\s+([^\s:;(){}.@"=]+)\s+=\s+(.+?)\s*$/ && $sig{$1}) {
            my ($x, $e) = ($1, $2);
            next if $e =~ /\bwhere\b|\bλ|\\|\blet\b/;
            next if $i < $#L && $L[$i + 1] =~ /^\s{3,}\S/ && $L[$i + 1] !~ /^\s+\S+\s+[:=]/;
            my @c = (@L,
                "\ndata _≡ᵒ_ {a} {A : Set a} (x : A) : A → Set a where\n  reflᵒ : x ≡ᵒ x\n",
                "pinᵒ : $x ≡ᵒ ($e)\n", "pinᵒ = reflᵒ\n");
            push @opqv, ["append: pinᵒ : $x ≡ᵒ ($e)", \@c];
            last if @opqv >= 2;
        }
    }
}

# Interleave so each kind gets a turn before any gets a second.
my @order;
push @order, ['eqlit', shift @eqv] if @eqv;
push @order, ['loop', shift @loopv] if @loopv;
push @order, ['dropcl', shift @dropv] if @dropv;
push @order, ['conswap', shift @conv] if @conv;
push @order, ['ivswap', shift @ivv] if @ivv;
push @order, ['opaqueleak', shift @opqv] if @opqv;
push @order, ['negpos', shift @negv] if @negv;
push @order, ['bigcon', shift @bigv] if @bigv;
push @order, ['hiding', shift @hidv] if @hidv;
push @order, ['eqswap', shift @eqv] if @eqv;
push @order, map { ['loop', $_] } @loopv;
push @order, map { ['ivswap', $_] } @ivv;
push @order, map { ['opaqueleak', $_] } @opqv;
push @order, map { ['conswap', $_] } @conv;
push @order, map { ['eqlit', $_] } @eqv;
# evalpin has its own budget (EVALPIN_MAX, default 12): it is the only kind
# that tests evaluation, and a Bool function of two arguments alone is 8.
my $pinmax = $ENV{EVALPIN_MAX} // 24;
push @order, ['withswap', shift @withv] if @withv;
push @order, ['copatswap', shift @copv] if @copv;
push @order, map { ['withswap', $_] } @withv;
my @pins = ((map { ['instpin', $_] } @instv), (map { ['projpin', $_] } @projv),
            (map { ['pathpin', $_] } @pathv), (map { ['evalpin', $_] } @pinv));
splice @pins, $pinmax if @pins > $pinmax;

my $n = 0;
my $shape = 0;
for my $o (@order, @pins) {
    my ($kind, $v) = @$o;
    if ($kind !~ /pin$/) {
        next if $shape >= $max;
        $shape++;
    }
    my ($desc, $lines) = @$v;
    my $dir = "$outdir/$kind-$n";
    make_path($dir);
    open my $out, '>:encoding(UTF-8)', "$dir/$base" or die;
    print $out @$lines;
    close $out;
    print "$kind-$n\t$desc\n";
    $n++;
}
