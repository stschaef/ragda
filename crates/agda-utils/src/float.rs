//! `Agda.Utils.Float`: "Logically consistent comparison of floating point
//! numbers", and every other function the `primFloat*` rows of
//! `primitiveFunctions` call.
//!
//! Transcribed from `src/full/Agda/Utils/Float.hs` (Agda 2.9.0), plus the GHC
//! `base` functions it leans on that Rust does not have with the same
//! semantics: `show :: Double -> String` (`floatToDigits` and
//! `formatRealFloat`), `round`/`floor`/`ceiling` at `Integer`, `fromInteger`
//! and `fromRational` at `Double`, `decodeFloat`/`encodeFloat`,
//! `properFraction`, and the class-default `atan2`.
//!
//! # What is *not* plain Rust here, and why each one matters
//!
//! Every item below is a value on which the obvious Rust spelling gives a
//! different answer from the reference binary, and a different answer from a
//! primitive is a wrong accept with no error anywhere: `primShowFloat x ≡ "…"`
//! by `refl` typechecks for whichever string the primitive computes.
//!
//! * **`show`.**  Rust's `{:e}` is the *closest* shortest round-tripping digit
//!   string with *inclusive* rounding boundaries for an even mantissa.  GHC's
//!   `floatToDigits` is Burger & Dybvig's free-format algorithm with
//!   *exclusive* boundaries (`rn' < mDnN'`, `rn' + mUpN' > sN`), so on a
//!   boundary-exact value it emits one digit more: `show 1e23` is
//!   `"9.999999999999999e22"`, where Rust prints `1e23`.  Ported digit for
//!   digit over `BigUint`.
//! * **`round`.**  Haskell's is round-half-*even* (`round 2.5 = 2`); Rust's
//!   `f64::round` is half-away-from-zero.
//! * **`atan2`.**  `instance RealFloat Double` does not override the class
//!   default, which is a Haskell definition over `atan (y/x)`, not C's
//!   `atan2`: at `atan2 0.3 (-1)` the two differ in the last bit.
//! * **`asinh`.**  GHC calls the C library's `asinh`; Rust's `f64::asinh` is
//!   its own formula.  [`double_asinh`] is glibc's (fdlibm's) algorithm over
//!   the same `log`/`log1p` Rust's `ln`/`ln_1p` call.
//! * **`fromInteger`/`fromRational`.**  Correctly rounded, ties to even, at
//!   every magnitude including subnormals and overflow to infinity; a
//!   conversion through `u64`/`i128`/`f64` arithmetic is not.
//! * **`doubleDecode 0.0`.**  `decodeFloat 0 = (0, 0)` and `normalise` halves
//!   an even mantissa forever: upstream *does not terminate*.  That is a
//!   value, not an error, and [`Decoded::Diverges`] is how it is reported, so
//!   the caller can refuse rather than invent an answer.
//!
//! What *is* plain Rust: `doubleEq`/`doubleLe`/`doubleLt` really are `(==)`,
//! `(<=)` and `(<)` upstream (the file's own definitions), and
//! `truncateDouble = castWord64ToDouble . castDoubleToWord64` is the identity
//! on x86-64 SSE2, where there is no extended precision to truncate.  The
//! transcendental functions are the C library's, exactly as GHC's are, and so
//! are platform-dependent in the same way upstream's are.
//!
//! # NaN payloads are unobservable
//!
//! GHC's `0/0` is `0xFFF8000000000000` on x86-64 and Rust's `f64::NAN` is
//! `0x7FF8000000000000`.  Nothing here can tell them apart, which is what
//! makes it safe for arithmetic to produce whichever NaN the hardware does:
//! [`double_to_word64`] is `Nothing` for every NaN, [`double_denot_eq`] and
//! [`double_denot_ord`] go through it, `show` prints `NaN`, `doubleToRatio` is
//! `(0, 0)` and `doubleDecode` is `Nothing`.

use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, ToPrimitive, Zero};

/* -------------------------------------------------------------------------- */
/* Comparison                                                                 */
/* -------------------------------------------------------------------------- */

/// `doubleEq = (==)`.  IEEE equality: `NaN /= NaN` and `0.0 == -0.0`.
#[must_use]
pub fn double_eq(x: f64, y: f64) -> bool {
    x == y
}

/// `doubleLe = (<=)`.
#[must_use]
pub fn double_le(x: f64, y: f64) -> bool {
    x <= y
}

/// `doubleLt = (<)`.
#[must_use]
pub fn double_lt(x: f64, y: f64) -> bool {
    x < y
}

/// `doubleToWord64`: `Nothing` for every NaN, the bit pattern otherwise.
///
/// ```haskell
/// doubleToWord64 x
///   | isNaN x   = Nothing
///   | otherwise = Just (castDoubleToWord64 x)
/// ```
#[must_use]
pub fn double_to_word64(x: f64) -> Option<u64> {
    if x.is_nan() {
        None
    } else {
        Some(x.to_bits())
    }
}

/// `doubleDenotEq = (==) `on` doubleToWord64`: bitwise, with every NaN
/// identified.  So `0.0 /= -0.0` and `NaN == NaN`.
#[must_use]
pub fn double_denot_eq(x: f64, y: f64) -> bool {
    double_to_word64(x) == double_to_word64(y)
}

/// `doubleDenotOrd = compare `on` doubleToWord64`.  `Nothing < Just _`, so
/// NaN is least; after that the order is the unsigned order of bit patterns,
/// under which every negative number is above every positive one.
#[must_use]
pub fn double_denot_ord(x: f64, y: f64) -> Ordering {
    double_to_word64(x).cmp(&double_to_word64(y))
}

/// `isPosInf x = x > 0.0 && isInfinite x`.
#[must_use]
pub fn is_pos_inf(x: f64) -> bool {
    x > 0.0 && x.is_infinite()
}

/// `isNegInf x = x < 0.0 && isInfinite x`.
#[must_use]
pub fn is_neg_inf(x: f64) -> bool {
    x < 0.0 && x.is_infinite()
}

/// `isPosZero x = doubleDenotEq x 0.0`.
#[must_use]
pub fn is_pos_zero(x: f64) -> bool {
    double_denot_eq(x, 0.0)
}

/// `isNegZero x = doubleDenotEq x (-0.0)`.
#[must_use]
pub fn is_neg_zero(x: f64) -> bool {
    double_denot_eq(x, -0.0)
}

/// GHC's `isNegativeZero :: Double -> Bool`.
#[must_use]
pub fn is_negative_zero(x: f64) -> bool {
    x == 0.0 && x.is_sign_negative()
}

/// `asFinite`: `Just x` for a finite number, `Nothing` for NaN and the
/// infinities.
#[must_use]
pub fn as_finite(x: f64) -> Option<f64> {
    if x.is_nan() || x.is_infinite() {
        None
    } else {
        Some(x)
    }
}

/* -------------------------------------------------------------------------- */
/* Arithmetic                                                                 */
/* -------------------------------------------------------------------------- */

/// `truncateDouble = castWord64ToDouble . castDoubleToWord64`.
///
/// Upstream's point is to drop x87 extended precision.  An `f64` has none, so
/// this is the identity; it is kept so every row reads like its source line.
#[inline]
#[must_use]
pub fn truncate_double(x: f64) -> f64 {
    f64::from_bits(x.to_bits())
}

/// `intToDouble = truncateDouble . fromIntegral`, at `Nat` and at `Integer`.
///
/// `fromIntegral :: Integer -> Double` is correctly rounded, ties to even,
/// and overflows to an infinity (checked against GHC 9.10.3, the compiler
/// that built the reference `agda`).
#[must_use]
pub fn int_to_double(n: &BigInt) -> f64 {
    truncate_double(rational_to_double(n.sign() == Sign::Minus, n.magnitude(), &BigUint::one()))
}

/// `doublePlus x y = truncateDouble (x + y)`.
#[must_use]
pub fn double_plus(x: f64, y: f64) -> f64 {
    truncate_double(x + y)
}

/// `doubleMinus x y = truncateDouble (x - y)`.
#[must_use]
pub fn double_minus(x: f64, y: f64) -> f64 {
    truncate_double(x - y)
}

/// `doubleTimes x y = truncateDouble (x * y)`.
#[must_use]
pub fn double_times(x: f64, y: f64) -> f64 {
    truncate_double(x * y)
}

/// `doubleNegate = negate`.  Flips the sign bit, NaN and zero included.
#[must_use]
pub fn double_negate(x: f64) -> f64 {
    -x
}

/// `doubleDiv = (/)`.
#[must_use]
pub fn double_div(x: f64, y: f64) -> f64 {
    x / y
}

/// `doublePow x y = truncateDouble (x ** y)`; GHC's `(**)` at `Double` is C's
/// `pow`, which is what `f64::powf` calls.
#[must_use]
pub fn double_pow(x: f64, y: f64) -> f64 {
    truncate_double(x.powf(y))
}

/// `doubleSqrt = sqrt`.  Correctly rounded in hardware on both sides.
#[must_use]
pub fn double_sqrt(x: f64) -> f64 {
    x.sqrt()
}

/// `doubleExp x = truncateDouble (exp x)`.
#[must_use]
pub fn double_exp(x: f64) -> f64 {
    truncate_double(x.exp())
}

/// `doubleLog = log`.
#[must_use]
pub fn double_log(x: f64) -> f64 {
    x.ln()
}

/// `doubleSin = sin`.
#[must_use]
pub fn double_sin(x: f64) -> f64 {
    x.sin()
}

/// `doubleCos = cos`.
#[must_use]
pub fn double_cos(x: f64) -> f64 {
    x.cos()
}

/// `doubleTan = tan`.
#[must_use]
pub fn double_tan(x: f64) -> f64 {
    x.tan()
}

/// `doubleASin = asin`.
#[must_use]
pub fn double_asin(x: f64) -> f64 {
    x.asin()
}

/// `doubleACos = acos`.
#[must_use]
pub fn double_acos(x: f64) -> f64 {
    x.acos()
}

/// `doubleATan = atan`.
#[must_use]
pub fn double_atan(x: f64) -> f64 {
    x.atan()
}

/// `doubleATan2 = atan2`, which at `Double` is `RealFloat`'s class default —
/// **not** C's `atan2`, which differs from it in the last bit on ordinary
/// inputs (`atan2 0.3 (-1)`):
///
/// ```haskell
/// atan2 y x
///   | x > 0            =  atan (y/x)
///   | x == 0 && y > 0  =  pi/2
///   | x <  0 && y > 0  =  pi + atan (y/x)
///   |(x <= 0 && y < 0)            ||
///    (x <  0 && isNegativeZero y) ||
///    (isNegativeZero x && isNegativeZero y)
///                      = -atan2 (-y) x
///   | y == 0 && (x < 0 || isNegativeZero x)
///                       =  pi
///   | x==0 && y==0      =  y
///   | otherwise         =  x + y
/// ```
///
/// The recursive clause recurses once at most (its `-y` is positive or
/// `+0.0`, which the recursive call answers without recursing), so it is a
/// loop of one step here rather than a call.
#[must_use]
pub fn double_atan2(y: f64, x: f64) -> f64 {
    let pi = std::f64::consts::PI;
    let mut y = y;
    let mut negate = false;
    // At most two iterations: see the doc.
    loop {
        let r = if x > 0.0 {
            (y / x).atan()
        } else if x == 0.0 && y > 0.0 {
            pi / 2.0
        } else if x < 0.0 && y > 0.0 {
            pi + (y / x).atan()
        } else if (x <= 0.0 && y < 0.0)
            || (x < 0.0 && is_negative_zero(y))
            || (is_negative_zero(x) && is_negative_zero(y))
        {
            negate = !negate;
            y = -y;
            continue;
        } else if y == 0.0 && (x < 0.0 || is_negative_zero(x)) {
            pi
        } else if x == 0.0 && y == 0.0 {
            y
        } else {
            x + y
        };
        return if negate { -r } else { r };
    }
}

/// `doubleSinh = sinh`.
#[must_use]
pub fn double_sinh(x: f64) -> f64 {
    x.sinh()
}

/// `doubleCosh = cosh`.
#[must_use]
pub fn double_cosh(x: f64) -> f64 {
    x.cosh()
}

/// `doubleTanh = tanh`.
#[must_use]
pub fn double_tanh(x: f64) -> f64 {
    x.tanh()
}

/// `doubleASinh = asinh`, which GHC takes from the C library.  This is
/// glibc's `sysdeps/ieee754/dbl-64/s_asinh.c` (fdlibm's), over the same `log`
/// and `log1p` that `f64::ln` and `f64::ln_1p` call — *not* `f64::asinh`,
/// which is Rust's own formula and differs in the last bit.
#[must_use]
pub fn double_asinh(x: f64) -> f64 {
    // fdlibm's `ln2 = 6.93147180559945286227e-01`, the same double.
    const LN2: f64 = std::f64::consts::LN_2;
    const _: () = assert!(LN2.to_bits() == 0x3FE6_2E42_FEFA_39EF);
    let ix = ((x.to_bits() >> 32) as u32) & 0x7fff_ffff;
    if ix < 0x3e30_0000 {
        // |x| < 2**-28: `if (huge + x > one) return x;`, which always holds.
        return x;
    }
    let w = if ix > 0x41b0_0000 {
        // |x| > 2**28
        if ix >= 0x7ff0_0000 {
            return x + x; // inf or NaN
        }
        x.abs().ln() + LN2
    } else {
        let xa = x.abs();
        if ix > 0x4000_0000 {
            // 2**28 > |x| > 2.0
            (2.0 * xa + 1.0 / ((xa * xa + 1.0).sqrt() + xa)).ln()
        } else {
            // 2.0 > |x| > 2**-28
            let t = xa * xa;
            (xa + t / (1.0 + (1.0 + t).sqrt())).ln_1p()
        }
    };
    w.copysign(x)
}

/// `doubleACosh = acosh`.  Glibc's `acosh` is not reachable from safe Rust and
/// `f64::acosh` is Rust's own formula, so there is deliberately no Rust
/// definition here: see the `primFloatACosh` row for why that row needs none.
///
/// (`doubleATanh = atanh` likewise.)
pub const DOUBLE_ACOSH_ATANH_NOT_PORTED: () = ();

/* -------------------------------------------------------------------------- */
/* Rounding                                                                   */
/* -------------------------------------------------------------------------- */

/// The exact value of a finite double as `(negative, m, e)` with value
/// `±m * 2^e`, `m` the IEEE significand (subnormals at `e = -1074`).  `None`
/// for a non-finite one.
fn raw_parts(x: f64) -> Option<(bool, u64, i32)> {
    if !x.is_finite() {
        return None;
    }
    let bits = x.to_bits();
    let neg = bits >> 63 == 1;
    let bexp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    Some(if bexp == 0 {
        (neg, frac, -1074)
    } else {
        (neg, frac | (1u64 << 52), bexp - 1075)
    })
}

/// How to round the exact value of a finite double to an integer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rounding {
    /// `round`: to nearest, ties to even (Haskell's, not C's).
    HalfEven,
    /// `floor`.
    Floor,
    /// `ceiling`.
    Ceiling,
    /// `truncate`, i.e. `fst . properFraction`.
    Truncate,
}

/// Round a finite double to an `Integer`, exactly.
fn round_finite(x: f64, how: Rounding) -> Option<BigInt> {
    let (neg, m, e) = raw_parts(x)?;
    let m = BigUint::from(m);
    let mag = if e >= 0 {
        // Already an integer.
        m << (e as u64)
    } else {
        let sh = (-e) as u64;
        let q = &m >> sh;
        let r = &m - (&q << sh);
        if r.is_zero() {
            q
        } else {
            let half = BigUint::one() << (sh - 1);
            // `up` is "round the magnitude away from zero".
            let up = match how {
                Rounding::HalfEven => match r.cmp(&half) {
                    Ordering::Greater => true,
                    Ordering::Less => false,
                    Ordering::Equal => q.bit(0),
                },
                Rounding::Truncate => false,
                Rounding::Floor => neg,
                Rounding::Ceiling => !neg,
            };
            if up {
                q + 1u32
            } else {
                q
            }
        }
    };
    Some(BigInt::from_biguint(if neg { Sign::Minus } else { Sign::Plus }, mag))
}

/// `doubleRound = fmap round . asFinite`.  `round` is half-to-even.
#[must_use]
pub fn double_round(x: f64) -> Option<BigInt> {
    round_finite(as_finite(x)?, Rounding::HalfEven)
}

/// `doubleFloor = fmap floor . asFinite`.
#[must_use]
pub fn double_floor(x: f64) -> Option<BigInt> {
    round_finite(as_finite(x)?, Rounding::Floor)
}

/// `doubleCeiling = fmap ceiling . asFinite`.
#[must_use]
pub fn double_ceiling(x: f64) -> Option<BigInt> {
    round_finite(as_finite(x)?, Rounding::Ceiling)
}

/// `maxMantissa = (doubleRadix ^ toInteger doubleDigits) - 1 = 2^53 - 1`,
/// "the largest integer which can be represented as a Double without loss of
/// precision".  `minMantissa = - maxMantissa`.
pub const MAX_MANTISSA: i64 = (1i64 << 53) - 1;

/// `minExponent = toInteger $ (fst doubleRange - doubleDigits) - 1`
/// `= (-1021 - 53) - 1 = -1075`.
pub const MIN_EXPONENT: i64 = -1075;

/// `maxExponent = toInteger $ snd doubleRange - doubleDigits = 1024 - 53`.
pub const MAX_EXPONENT: i64 = 971;

/// `isSafeInteger`:
///
/// ```haskell
/// isSafeInteger x = case properFraction x of
///   (n, f) -> f == 0.0 && minMantissa <= n && n <= maxMantissa
/// ```
///
/// For a non-finite `x`, `properFraction` goes through `decodeFloat`, whose
/// answer for an infinity or a NaN has magnitude at least `2^1024`, so `n` is
/// out of range and the answer is `False` whatever `f` is.  For a finite one
/// `n` is the truncation and `f == 0.0` exactly when `x` is integral (`-0.0`
/// included: its `f` is `-0.0`, which `==` `0.0`).
#[must_use]
pub fn is_safe_integer(x: f64) -> bool {
    let Some(n) = round_finite(x, Rounding::Truncate) else {
        return false;
    };
    let integral = x.fract() == 0.0;
    integral && BigInt::from(-MAX_MANTISSA) <= n && n <= BigInt::from(MAX_MANTISSA)
}

/* -------------------------------------------------------------------------- */
/* Ratios and decoding                                                        */
/* -------------------------------------------------------------------------- */

/// `fromRational` at `Double` (GHC's `rationalToDouble` / `fromRat''`), on a
/// non-negative ratio `num / den` with `den > 0`, then negated if `neg`.
///
/// Correctly rounded, ties to even, at every magnitude: one rounding at the
/// 53-bit position for a normal result, at `2^-1074` for a subnormal one, and
/// an infinity once the rounded value reaches `2^1024`.  `num = 0` is `+0.0`
/// (`encodeFloat 0 0`), whatever `neg` says.
fn rational_to_double(neg: bool, num: &BigUint, den: &BigUint) -> f64 {
    if num.is_zero() {
        return 0.0;
    }
    // Pick `e` with `2^52 <= num / (den * 2^e) < 2^53`, clamped at the
    // subnormal exponent.
    let lb = |a: &BigUint| a.bits() as i64;
    let mut e = lb(num) - lb(den) - 53;
    let scaled = |e: i64| -> (BigUint, BigUint) {
        if e >= 0 {
            (num.clone(), den << (e as u64))
        } else {
            (num << ((-e) as u64), den.clone())
        }
    };
    let two52 = BigUint::one() << 52u32;
    let two53 = BigUint::one() << 53u32;
    let (mut n, mut d) = scaled(e);
    // `num/den` is in `(2^(k-1), 2^(k+1))` for `k = lb num - lb den`, so the
    // quotient is in `(2^51, 2^54)`: at most one step either way.
    if n >= &d * &two53 {
        e += 1;
        (n, d) = scaled(e);
    } else if n < &d * &two52 {
        e -= 1;
        (n, d) = scaled(e);
    }
    if e < -1074 {
        e = -1074;
        (n, d) = scaled(e);
    }
    let q = &n / &d;
    let r = &n - &q * &d;
    let twice = &r << 1u32;
    let up = match twice.cmp(&d) {
        Ordering::Greater => true,
        Ordering::Less => false,
        Ordering::Equal => q.bit(0),
    };
    let mut q = if up { q + 1u32 } else { q };
    if q == two53 {
        q = two52.clone();
        e += 1;
    }
    let bits = if e > 971 {
        f64::INFINITY.to_bits()
    } else {
        let q = q.to_u64().unwrap_or(0);
        if q >= 1u64 << 52 {
            (((e + 1075) as u64) << 52) | (q - (1u64 << 52))
        } else {
            // Subnormal: `e == -1074`, and a `q` of `2^52` became normal above.
            q
        }
    };
    let v = f64::from_bits(bits);
    if neg {
        -v
    } else {
        v
    }
}

/// `doubleToRatio`:
///
/// ```haskell
/// doubleToRatio x
///   | isNaN      x = (0, 0)
///   | isInfinite x = (signum (floor x), 0)
///   | otherwise    = let r = toRational x in (numerator r, denominator r)
/// ```
///
/// `toRational` is exact and reduced, with a positive denominator; `-0.0` is
/// `0 % 1`.
#[must_use]
pub fn double_to_ratio(x: f64) -> (BigInt, BigInt) {
    if x.is_nan() {
        return (BigInt::zero(), BigInt::zero());
    }
    if x.is_infinite() {
        let s = if x < 0.0 { -1 } else { 1 };
        return (BigInt::from(s), BigInt::zero());
    }
    let Some((neg, m, e)) = raw_parts(x) else {
        return (BigInt::zero(), BigInt::zero());
    };
    if m == 0 {
        return (BigInt::zero(), BigInt::one());
    }
    let sign = if neg { Sign::Minus } else { Sign::Plus };
    if e >= 0 {
        return (BigInt::from_biguint(sign, BigUint::from(m) << (e as u64)), BigInt::one());
    }
    // Cancel the common powers of two.
    let tz = i64::from(m.trailing_zeros()).min(i64::from(-e));
    let m = m >> tz;
    let den_exp = (-e) as i64 - tz;
    (
        BigInt::from_biguint(sign, BigUint::from(m)),
        BigInt::from_biguint(Sign::Plus, BigUint::one() << (den_exp as u64)),
    )
}

/// `ratioToDouble`:
///
/// ```haskell
/// ratioToDouble n d
///   | d == 0 = case compare n 0 of
///       LT -> negativeInfinity
///       EQ -> nan
///       GT -> positiveInfinity
///   | otherwise = fromRational (n % d)
/// ```
#[must_use]
pub fn ratio_to_double(n: &BigInt, d: &BigInt) -> f64 {
    if d.is_zero() {
        return match n.sign() {
            Sign::Minus => f64::NEG_INFINITY,
            Sign::NoSign => f64::NAN,
            Sign::Plus => f64::INFINITY,
        };
    }
    // `n % d` normalises the sign onto the numerator; the value is the same.
    let neg = (n.sign() == Sign::Minus) != (d.sign() == Sign::Minus);
    rational_to_double(neg, n.magnitude(), d.magnitude())
}

/// What `doubleDecode` does with its argument.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Decoded {
    /// `Nothing`: NaN or an infinity.
    Nothing,
    /// `Just (mantissa, exponent)`, with an odd mantissa.
    Just(BigInt, BigInt),
    /// `±0.0`: `decodeFloat 0 = (0, 0)` and `normalise` halves an even
    /// mantissa forever, so upstream never returns.  The reference binary
    /// really does hang on `primFloatDecode 0.0` (measured: still running
    /// after 30 s).
    Diverges,
}

/// `doubleDecode`:
///
/// ```haskell
/// doubleDecode x
///   | isNaN      x = Nothing
///   | isInfinite x = Nothing
///   | otherwise    = Just (uncurry normalise (second toInteger (decodeFloat x)))
///   where
///     normalise mantissa exponent
///       | even mantissa = normalise (mantissa `div` 2) (exponent + 1)
///       | otherwise = (mantissa, exponent)
/// ```
///
/// `decodeFloat` normalises a subnormal's mantissa into `[2^52, 2^53)` first,
/// but `normalise` then strips every factor of two anyway, so the answer is
/// the unique odd `m` and `e` with `x = m * 2^e` either way.
#[must_use]
pub fn double_decode(x: f64) -> Decoded {
    let Some((neg, m, e)) = raw_parts(x) else {
        return Decoded::Nothing;
    };
    if m == 0 {
        return Decoded::Diverges;
    }
    let tz = m.trailing_zeros();
    let m = m >> tz;
    let e = i64::from(e) + i64::from(tz);
    let m = BigInt::from(m);
    Decoded::Just(if neg { -m } else { m }, BigInt::from(e))
}

/// `doubleEncode`:
///
/// ```haskell
/// doubleEncode mantissa exponent
///   = if minMantissa <= mantissa && mantissa <= maxMantissa &&
///        minExponent <= exponent && exponent <= maxExponent
///     then Just (encodeFloat mantissa (fromInteger exponent))
///     else Nothing
/// ```
///
/// GHC's `encodeFloat` at a mantissa this small is `ldexp ((double) m, e)`:
/// the conversion is exact and `ldexp` rounds once, ties to even, which is
/// what [`rational_to_double`] does with `m * 2^e`.  `encodeFloat 0 e` is
/// `+0.0`.
#[must_use]
pub fn double_encode(mantissa: &BigInt, exponent: &BigInt) -> Option<f64> {
    let in_range = BigInt::from(-MAX_MANTISSA) <= *mantissa
        && *mantissa <= BigInt::from(MAX_MANTISSA)
        && BigInt::from(MIN_EXPONENT) <= *exponent
        && *exponent <= BigInt::from(MAX_EXPONENT);
    if !in_range {
        return None;
    }
    let e = exponent.to_i64()?;
    let neg = mantissa.sign() == Sign::Minus;
    let m = mantissa.magnitude();
    Some(if e >= 0 {
        rational_to_double(neg, &(m << (e as u64)), &BigUint::one())
    } else {
        rational_to_double(neg, m, &(BigUint::one() << ((-e) as u64)))
    })
}

/* -------------------------------------------------------------------------- */
/* Showing                                                                    */
/* -------------------------------------------------------------------------- */

/// GHC's `floatToDigits 10` on a non-negative finite double: the digits and
/// the exponent `k` with `x = 0.d1d2… * 10^k`.  `floatToDigits _ 0 = ([0], 0)`.
///
/// Transcribed from `GHC.Float`, Burger & Dybvig's free-format algorithm:
///
/// ```haskell
///   (r, s, mUp, mDn) =
///    if e >= 0 then
///     let be = expt b e in
///     if f == expt b (p-1) then
///       (f*be*b*2, 2*b, be*b, be)     -- according to Burger and Dybvig
///     else
///       (f*be*2, 2, be, be)
///    else
///     if e > minExp && f == expt b (p-1) then
///       (f*b*2, expt b (-e+1)*2, b, 1)
///     else
///       (f*2, expt b (-e)*2, 1, 1)
///   ...
///   gen ds rn sN mUpN mDnN =
///    let (dn, rn') = (rn * base) `quotRem` sN
///        mUpN' = mUpN * base
///        mDnN' = mDnN * base
///    in case (rn' < mDnN', rn' + mUpN' > sN) of
///     (True,  False) -> dn : ds
///     (False, True)  -> dn+1 : ds
///     (True,  True)  -> if rn' * 2 < sN then dn : ds else dn+1 : ds
///     (False, False) -> gen (dn:ds) rn' sN mUpN' mDnN'
/// ```
///
/// `(f, e)` is `decodeFloat` with a subnormal's mantissa shifted back down to
/// `e = minExp = -1074`, which is the IEEE significand and exponent directly.
/// `k` is the least `n` with `r + mUp <= 10^n * s` (upstream's `fixup` from an
/// estimate that never overshoots); the estimate here is a safe lower bound
/// and the same `fixup` loop climbs from it.
#[must_use]
pub fn float_to_digits(x: f64) -> (Vec<u8>, i32) {
    if x == 0.0 {
        return (vec![0], 0);
    }
    let Some((_, f, e)) = raw_parts(x) else {
        return (vec![0], 0);
    };
    const MIN_EXP: i32 = -1074;
    let fb = BigUint::from(f);
    let hidden = f == 1u64 << 52;
    let pow2 = |k: i32| BigUint::one() << (k as u64);
    let (r, s, m_up, m_dn) = if e >= 0 {
        let be = pow2(e);
        if hidden {
            (&fb * &be * 4u32, BigUint::from(4u32), &be * 2u32, be)
        } else {
            (&fb * &be * 2u32, BigUint::from(2u32), be.clone(), be)
        }
    } else if e > MIN_EXP && hidden {
        (&fb * 4u32, pow2(-e + 1) * 2u32, BigUint::from(2u32), BigUint::one())
    } else {
        (&fb * 2u32, pow2(-e) * 2u32, BigUint::one(), BigUint::one())
    };
    let ten = BigUint::from(10u32);
    let pow10 = |n: i32| ten.pow(n as u32);
    // A lower bound on `k`: `x >= 2^(bits f - 1 + e)`, so `log10 x` is at
    // least that times `log10 2`; one less for the float error.
    let lx = (64 - f.leading_zeros()) as i32 - 1 + e;
    let mut k = ((f64::from(lx) * std::f64::consts::LOG10_2).floor() as i32) - 1;
    let r_up = &r + &m_up;
    loop {
        let ok = if k >= 0 {
            r_up <= pow10(k) * &s
        } else {
            pow10(-k) * &r_up <= s
        };
        if ok {
            break;
        }
        k += 1;
    }
    let (mut rn, s_n, mut m_up_n, mut m_dn_n) = if k >= 0 {
        (r, &s * pow10(k), m_up, m_dn)
    } else {
        let bk = pow10(-k);
        (&r * &bk, s, &m_up * &bk, &m_dn * &bk)
    };
    let mut ds = Vec::new();
    loop {
        let t = &rn * 10u32;
        let dn = &t / &s_n;
        let rn2 = &t - &dn * &s_n;
        let dn = dn.to_u8().unwrap_or(0);
        m_up_n *= 10u32;
        m_dn_n *= 10u32;
        let lo = rn2 < m_dn_n;
        let hi = &rn2 + &m_up_n > s_n;
        match (lo, hi) {
            (true, false) => {
                ds.push(dn);
                break;
            }
            (false, true) => {
                ds.push(dn + 1);
                break;
            }
            (true, true) => {
                ds.push(if &rn2 * 2u32 < s_n { dn } else { dn + 1 });
                break;
            }
            (false, false) => {
                ds.push(dn);
                rn = rn2;
            }
        }
    }
    (ds, k)
}

/// `intToDigit`, which is what `formatRealFloat` maps the digits through.
fn int_to_digit(d: u8) -> char {
    match d {
        0..=9 => char::from(b'0' + d),
        _ => char::from(b'a' + (d - 10)),
    }
}

/// `show :: Double -> String`: `showSignedFloat showFloat 0`, i.e.
/// `formatRealFloat FFGeneric Nothing` with a leading `-` for a negative
/// number or `-0.0`:
///
/// ```haskell
/// formatRealFloatAlt fmt decs alt x
///    | isNaN x                   = "NaN"
///    | isInfinite x              = if x < 0 then "-Infinity" else "Infinity"
///    | x < 0 || isNegativeZero x = '-':doFmt fmt (floatToDigits (toInteger base) (-x))
///    | otherwise                 = doFmt fmt (floatToDigits (toInteger base) x)
///  where
///   doFmt format (is, e) =
///     let ds = map intToDigit is in
///     case format of
///      FFGeneric ->
///       doFmt (if e < 0 || e > 7 then FFExponent else FFFixed) (is,e)
///      FFExponent ->            -- decs = Nothing
///         let show_e' = show (e-1) in
///         case ds of
///           "0"     -> "0.0e0"
///           [d]     -> d : ".0e" ++ show_e'
///           (d:ds') -> d : '.' : ds' ++ "e" ++ show_e'
///      FFFixed ->               -- decs = Nothing
///       let mk0 ls = case ls of { "" -> "0" ; _ -> ls} in
///          | e <= 0    -> "0." ++ replicate (-e) '0' ++ ds
///          | otherwise ->
///             let f 0 s    rs  = mk0 (reverse s) ++ '.':mk0 rs
///                 f n s    ""  = f (n-1) ('0':s) ""
///                 f n s (r:rs) = f (n-1) (r:s) rs
///             in f e "" ds
/// ```
#[must_use]
pub fn show_double(x: f64) -> String {
    if x.is_nan() {
        return "NaN".to_owned();
    }
    if x.is_infinite() {
        return if x < 0.0 { "-Infinity" } else { "Infinity" }.to_owned();
    }
    let mut out = String::new();
    let a = if x < 0.0 || is_negative_zero(x) {
        out.push('-');
        -x
    } else {
        x
    };
    let (is, e) = float_to_digits(a);
    let ds: Vec<char> = is.iter().map(|&d| int_to_digit(d)).collect();
    if !(0..=7).contains(&e) {
        let show_e = (e - 1).to_string();
        match ds.as_slice() {
            ['0'] => out.push_str("0.0e0"),
            [d] => {
                out.push(*d);
                out.push_str(".0e");
                out.push_str(&show_e);
            }
            [d, rest @ ..] => {
                out.push(*d);
                out.push('.');
                out.extend(rest);
                out.push('e');
                out.push_str(&show_e);
            }
            [] => {}
        }
    } else if e <= 0 {
        out.push_str("0.");
        for _ in 0..-e {
            out.push('0');
        }
        out.extend(&ds);
    } else {
        // `f e "" ds`: the first `e` digits (padded with zeros) before the
        // point, the rest after it, each side `mk0`'d.
        let e = e as usize;
        let mut int_part: String = ds.iter().take(e).collect();
        while int_part.len() < e {
            int_part.push('0');
        }
        let frac: String = ds.iter().skip(e).collect();
        out.push_str(if int_part.is_empty() { "0" } else { &int_part });
        out.push('.');
        out.push_str(if frac.is_empty() { "0" } else { &frac });
    }
    out
}

/// `toStringWithoutDotZero`: `show`, minus a trailing `.0`.
#[must_use]
pub fn to_string_without_dot_zero(d: f64) -> String {
    let s = show_double(d);
    match s.strip_suffix(".0") {
        Some(t) => t.to_owned(),
        None => s,
    }
}

#[cfg(test)]
mod tests;
