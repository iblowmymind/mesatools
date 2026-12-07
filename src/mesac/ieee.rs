//! IeeeFloat (the compiler's Real interface) and IeeePack: REAL literals and
//! the REAL operations pass 1 and pass 4 fold, bit-exact with the Mesa code.
//!
//! A REAL is its IEEE single bits as a `u32` (LOOPHOLE to LongNumber: the
//! high word holds sign and exponent). INTEGER arithmetic on exponents wraps
//! at 16 bits as Mesa's does, and the Inline operations (BITSHIFT, LongMult)
//! work on 16-bit words.
//!
//! The module variable thisTimeExceptions lives in an `Ieee` value; the free
//! functions use a fresh one, which is what the compiler's callers see
//! (PairToReal clears it, Negate and Abs do not use it). The signal
//! RealException, which every caller catches and RESUMEs, is the returned
//! `Option<ExceptionFlags>`: `Some(flags)` when Pack raised it.

/// Real.NumberType.
pub mod number_type {
    pub const NORMAL: u32 = 0;
    pub const ZERO: u32 = 1;
    pub const INFINITY: u32 = 2;
    pub const NAN: u32 = 3;
}

/// Real.Exception: bit `1 << e` of an ExceptionFlags.
pub mod exception {
    pub const FIX_OVERFLOW: u32 = 0;
    pub const INEXACT_RESULT: u32 = 1;
    pub const INVALID_OPERATION: u32 = 2;
    pub const DIVISION_BY_ZERO: u32 = 3;
    pub const OVERFLOW: u32 = 4;
    pub const UNDERFLOW: u32 = 5;
}

/// Real.ExceptionFlags (PACKED ARRAY Exception OF BOOLEAN) as a bit set.
pub type ExceptionFlags = u8;

pub const NO_EXCEPTIONS: ExceptionFlags = 0;

fn flag(e: u32) -> ExceptionFlags { 1 << e }

/// Real.Extended.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Extended {
    pub type_: u32,
    pub sign: bool,
    pub exp: i32,
    pub frac: u32,
}

pub const PLUS_ZERO: u32 = 0o00000000000;
pub const MINUS_ZERO: u32 = 0o20000000000;
pub const PLUS_INFINITY: u32 = 0o17740000000;
pub const MINUS_INFINITY: u32 = 0o37740000000;
const TRAP_NON_TRAPPING_NAN: u32 = 1;
const TRAP_TRAPPING_NAN: u32 = 2;

const HI_BIT: u16 = 0o100000;
const EXPONENT_BIAS: i16 = 127;
const EXPONENT_MASK: u16 = 0o077600;
const EXPONENT_SHIFT: i32 = 7;
const HI_FRACTION_MASK: u16 = 0o177;
const FRACTION_SHIFT: i32 = 8;
const LEAST_SIGNIFICAND_BIT: u32 = 0o400;
const HIDDEN_BIT: u16 = 0o100000;
const STICKY_BITS: u16 = 0o77;
const HALF_LC: u32 = 0o20000000000;
const SIGN_BIT: u16 = 0o100000;
const EXP_SINGLE_MAX: i16 = 127;
const EXP_SINGLE_MIN: i16 = -126;
const DENORMALIZED_EXPONENT: i16 = -127;
const NAN_EXPONENT: i16 = 128;

/// fpmode = [nm: warning, round: rn].
const FPMODE_NORMALIZING: bool = false;
/// RoundingMode.
const RN: u32 = 0;
const RZ: u32 = 1;
const RM: u32 = 2;
const RP: u32 = 3;
const FPMODE_ROUND: u32 = RN;

/// enableFlags = [invalidOperation, divisionByZero, overflow].
const ENABLE_FLAGS: ExceptionFlags =
    (1 << exception::INVALID_OPERATION) | (1 << exception::DIVISION_BY_ZERO) | (1 << exception::OVERFLOW);

/// Inline.BITSHIFT on a word: a positive count shifts left, a negative one
/// right (logically); 16 or more places give 0.
fn bitshift(v: u16, count: i32) -> u16 {
    if count >= 16 || count <= -16 {
        0
    } else if count >= 0 {
        v << count
    } else {
        v >> -count
    }
}

fn hi(v: u32) -> u16 { (v >> 16) as u16 }
fn lo(v: u32) -> u16 { v as u16 }
fn mk(high: u16, low: u16) -> u32 { ((high as u32) << 16) | low as u32 }
fn with_hi(v: u32, high: u16) -> u32 { mk(high, lo(v)) }
fn with_lo(v: u32, low: u16) -> u32 { mk(hi(v), low) }
fn bit_on(a: u16, b: u16) -> bool { a & b != 0 }
fn normalized(g: u16) -> bool { g & HIDDEN_BIT != 0 }

/// IeeePack.Ext: [det: [sign, sticky, blank, type], exp, frac].
#[derive(Clone, Copy, Debug, Default)]
struct Ext {
    sign: bool,
    sticky: bool,
    type_: u32,
    exp: i16,
    frac: u32,
}

/// IeeeIOA's PowTen [f, e].
#[derive(Clone, Copy)]
struct PowTen {
    f: u32,
    e: i16,
}

struct TenTable {
    tens: [PowTen; 14],
    t26: PowTen,
    t39: PowTen,
}

const fn pt(f: u32, e: i16) -> PowTen { PowTen { f, e } }

static POS_TABLE: TenTable = TenTable {
    tens: [
        pt(0o20000000000, 0), pt(0o24000000000, 3),
        pt(0o31000000000, 6), pt(0o37200000000, 9),
        pt(0o23420000000, 13), pt(0o30324000000, 16),
        pt(0o36411000000, 19), pt(0o23045500000, 23),
        pt(0o27657020000, 26), pt(0o35632624000, 29),
        pt(0o22500574400, 33), pt(0o27220733500, 36),
        pt(0o35065122420, 39), pt(0o22141163452, 43),
    ],
    t26: pt(0o24533722672, 86),
    t39: pt(0o27405037645, 129),
};

static NEG_TABLE: TenTable = TenTable {
    tens: [
        pt(0o20000000000, 0), pt(0o31463146315, -4),
        pt(0o24365605075, -7), pt(0o20304467230, -10),
        pt(0o32155613531, -14), pt(0o24761326107, -17),
        pt(0o20615736406, -20), pt(0o32657712326, -24),
        pt(0o25363073422, -27), pt(0o21134057501, -30),
        pt(0o33371577317, -34), pt(0o25772777414, -37),
        pt(0o21457146011, -40), pt(0o34113411502, -44),
    ],
    t26: pt(0o30604403045, -87),
    t39: pt(0o25616276613, -130),
};

/// The state of IeeePack (its variable thisTimeExceptions).
#[derive(Clone, Copy, Debug, Default)]
pub struct Ieee {
    pub this_time_exceptions: ExceptionFlags,
}

impl Ieee {
    fn mul_extended(&self, x: Ext, y: Ext) -> Ext {
        let mut z = Ext {
            exp: x.exp.wrapping_add(y.exp).wrapping_add(1),
            sign: x.sign != y.sign,
            type_: number_type::NORMAL,
            sticky: x.sticky || y.sticky,
            frac: 0,
        };
        let (mut h, mut l) = mul32(x.frac, y.frac);
        // normalize 64
        while !bit_on(hi(h), HI_BIT) {
            h = h.wrapping_add(h);
            if bit_on(hi(l), HI_BIT) {
                h = with_lo(h, lo(h) | 1);
            }
            l = l.wrapping_add(l);
            z.exp = z.exp.wrapping_sub(1);
        }
        z.frac = h;
        // Round to 32 bits.
        if l > HALF_LC || (l == HALF_LC && bit_on(lo(z.frac), 1)) {
            // Overflow
            z.frac = z.frac.wrapping_add(1);
            if z.frac < h {
                z.frac = rshift1in1(z.frac);
                z.exp = z.exp.wrapping_add(1);
            }
        }
        if l != 0 {
            z.sticky = true;
        }
        z
    }

    fn scale(&self, mut x: Ext, exp10: i16) -> Ext {
        if exp10 == 0 {
            return x;
        }
        let big = exp10 < 0;
        let table = if big { &NEG_TABLE } else { &POS_TABLE };
        let mut exp10 = exp10.wrapping_abs();
        let mul = match exp10 {
            1..=13 => table.tens[exp10 as usize],
            14..=25 => {
                x = self.mul_extended(x, cv_ext(table.tens[13]));
                table.tens[(exp10 - 13) as usize]
            }
            26 => table.t26,
            27..=38 => {
                x = self.mul_extended(x, cv_ext(table.t26));
                table.tens[(exp10 - 26) as usize]
            }
            39 => table.t39,
            40..=52 => {
                x = self.mul_extended(x, cv_ext(table.t39));
                table.tens[(exp10 - 39) as usize]
            }
            _ => {
                while exp10 > 52 {
                    x = self.mul_extended(x, cv_ext(table.t39));
                    exp10 -= 39;
                }
                // ABS[FIRST[INTEGER]] is negative: Mesa recurses forever.
                assert!(exp10 > 0, "IeeePack.Scale: exponent out of range");
                return self.scale(x, if big { -exp10 } else { exp10 });
            }
        };
        let y = cv_ext(mul);
        self.mul_extended(x, y)
    }

    /// Real.PairToReal: fr * 10^exp10.
    pub fn pair_to_real(&mut self, fr: i32, exp10: i32) -> (u32, Option<ExceptionFlags>) {
        self.this_time_exceptions = NO_EXCEPTIONS;
        if fr == 0 {
            return (PLUS_ZERO, None);
        }
        let mut y = Ext { exp: 31, sign: fr < 0, sticky: false, type_: number_type::NORMAL, frac: 0 };
        y.frac = if y.sign { fr.wrapping_neg() } else { fr } as u32;
        post_normalize(&mut y);
        y = self.scale(y, exp10 as i16);
        self.step_two(&mut y);
        self.pack(&mut y)
    }

    /// Real.RealToExtended.
    pub fn real_to_extended(&mut self, a: u32) -> Extended {
        let ext = self.unpack(a);
        Extended { type_: ext.type_, sign: ext.sign, exp: ext.exp as i32, frac: ext.frac }
    }

    /// Real.ExtendedToReal.
    pub fn extended_to_real(&mut self, e: Extended) -> (u32, Option<ExceptionFlags>) {
        let mut ext = Ext { sign: e.sign, sticky: false, type_: e.type_, exp: e.exp as i16, frac: e.frac };
        self.pack(&mut ext)
    }

    fn set_inexact_result(&mut self) { self.this_time_exceptions |= flag(exception::INEXACT_RESULT) }
    fn set_invalid_operation(&mut self) { self.this_time_exceptions |= flag(exception::INVALID_OPERATION) }
    fn set_underflow(&mut self) { self.this_time_exceptions |= flag(exception::UNDERFLOW) }
    fn set_overflow(&mut self) { self.this_time_exceptions |= flag(exception::OVERFLOW) }
    fn exc(&self, e: u32) -> bool { self.this_time_exceptions & flag(e) != 0 }

    /// Separate the packed REAL into its component elements.
    fn unpack(&mut self, r: u32) -> Ext {
        let mut z = Ext { sticky: false, sign: bit_on(hi(r), HI_BIT), ..Ext::default() };
        z.exp = bitshift(hi(r) & EXPONENT_MASK, -EXPONENT_SHIFT) as i16;
        z.exp = z.exp.wrapping_sub(EXPONENT_BIAS);
        z.type_ = number_type::NORMAL;
        z.frac = r;
        z.frac = with_hi(z.frac, HI_FRACTION_MASK & hi(z.frac));
        match z.exp {
            DENORMALIZED_EXPONENT => {
                // denormalized or zero
                if z.frac == 0 {
                    z.type_ = number_type::ZERO;
                } else {
                    z.exp = EXP_SINGLE_MIN;
                    z.frac = long_shift(z.frac, FRACTION_SHIFT);
                    if FPMODE_NORMALIZING {
                        post_normalize(&mut z);
                    }
                }
            }
            NAN_EXPONENT => {
                // infinity or nan
                if z.frac == 0 {
                    z.type_ = number_type::INFINITY;
                } else {
                    z.type_ = number_type::NAN;
                    if z.frac == TRAP_TRAPPING_NAN {
                        self.set_invalid_operation();
                    }
                }
            }
            _ => {
                z.frac = long_shift(z.frac, FRACTION_SHIFT);
                z.frac = with_hi(z.frac, HIDDEN_BIT | hi(z.frac));
            }
        }
        z
    }

    /// Stuff the components back into the packed REAL.
    fn pack(&mut self, z: &mut Ext) -> (u32, Option<ExceptionFlags>) {
        let mut trap = false;
        let mut signal = None;
        if self.this_time_exceptions != NO_EXCEPTIONS {
            if self.exc(exception::INVALID_OPERATION) {
                z.type_ = number_type::NAN;
                if z.frac == 0 {
                    z.frac = TRAP_NON_TRAPPING_NAN;
                }
            }
            for i in exception::FIX_OVERFLOW..=exception::UNDERFLOW {
                trap = trap || (ENABLE_FLAGS & flag(i) != 0 && self.exc(i));
            }
            if trap {
                signal = Some(self.this_time_exceptions);
            }
            self.fixup_procedure(z);
        }
        (usual_pack(*z), signal)
    }

    fn fixup_procedure(&mut self, vp: &mut Ext) {
        if self.exc(exception::UNDERFLOW) {
            denormalize(vp, vp.exp.wrapping_sub(EXP_SINGLE_MIN) as i32);
            vp.exp = DENORMALIZED_EXPONENT;
        }
        if self.exc(exception::OVERFLOW) {
            vp.type_ = number_type::INFINITY;
        }
    }

    fn round(&mut self, z: &mut Ext) {
        // GRS: the 3-bit number formed by G, R and (IF S THEN 1 ELSE 0).
        let grs_of = |g: u16, sticky: bool| -> i32 {
            let s = bit_on(g, STICKY_BITS) || sticky;
            let mut g = bitshift(g & 0o300, -5) as i32;
            if s {
                g += 1;
            }
            g
        };
        // The fraction should be normalized here!
        let mut grs = grs_of(lo(z.frac), z.sticky);
        if grs == 0 {
            return;
        }
        self.set_inexact_result();
        let plus1 = match FPMODE_ROUND {
            RN => {
                if z.sign {
                    grs = 8 - grs;
                }
                grs > 4 || (grs == 4 && lo(z.frac) as u32 & LEAST_SIGNIFICAND_BIT != 0)
            }
            RZ => false,
            RM => z.sign,
            RP => !z.sign,
            _ => unreachable!(),
        };
        if plus1 {
            let temp = z.frac;
            z.frac = z.frac.wrapping_add(LEAST_SIGNIFICAND_BIT);
            if z.frac <= temp {
                // better overflow detect!
                z.frac = rshift1in1(z.frac);
                z.exp = z.exp.wrapping_add(1);
            }
        }
    }

    fn step_two(&mut self, z: &mut Ext) {
        if z.type_ != number_type::NORMAL {
            return;
        }
        if z.exp <= EXP_SINGLE_MIN && (z.exp < EXP_SINGLE_MIN || !normalized(hi(z.frac))) {
            self.set_underflow();
        }
        self.round(z);
        if !normalized(hi(z.frac)) && z.exp != DENORMALIZED_EXPONENT && !self.exc(exception::UNDERFLOW) {
            self.set_invalid_operation();
        } else if z.exp > EXP_SINGLE_MAX {
            self.set_overflow();
        }
    }
}

fn cv_ext(t: PowTen) -> Ext { Ext { sticky: false, sign: false, type_: number_type::NORMAL, frac: t.f, exp: t.e } }

fn usual_pack(mut z: Ext) -> u32 {
    match z.type_ {
        number_type::ZERO => return if z.sign { MINUS_ZERO } else { PLUS_ZERO },
        number_type::INFINITY => return if z.sign { MINUS_INFINITY } else { PLUS_INFINITY },
        number_type::NAN => z.exp = NAN_EXPONENT,
        _ => z.frac = long_shift(z.frac, -FRACTION_SHIFT),
    }
    // clear hidden bit
    z.frac = with_hi(z.frac, hi(z.frac) & HI_FRACTION_MASK);
    if !(-127..=128).contains(&z.exp) {
        panic!("IeeePack.UsualPack: exponent {} out of range", z.exp);
    }
    let e = bitshift(z.exp.wrapping_add(EXPONENT_BIAS) as u16, EXPONENT_SHIFT);
    z.frac = with_hi(z.frac, hi(z.frac) | e);
    if z.sign {
        z.frac = with_hi(z.frac, hi(z.frac) | SIGN_BIT);
    }
    z.frac
}

fn rshift1in1(z: u32) -> u32 {
    let mut vl = z;
    vl = with_lo(vl, bitshift(lo(vl), -1));
    if bit_on(hi(vl), 1) {
        vl = with_lo(vl, lo(vl) | HI_BIT);
    }
    vl = with_hi(vl, HIDDEN_BIT | bitshift(hi(vl), -1));
    vl
}

fn lshift(z: u32) -> u32 {
    let mut vl = z;
    vl = with_hi(vl, bitshift(hi(vl), 1));
    if bit_on(lo(vl), HI_BIT) {
        vl = with_hi(vl, hi(vl) | 1);
    }
    vl = with_lo(vl, bitshift(lo(vl), 1));
    vl
}

/// Inline.LongMult.
fn long_mult(a: u16, b: u16) -> u32 { a as u32 * b as u32 }

fn mul32(x: u32, y: u32) -> (u32, u32) {
    let mut l = long_mult(lo(x), lo(y));
    let h = long_mult(hi(x), hi(y));
    let t1 = long_mult(hi(x), lo(y));
    let t2 = long_mult(lo(x), hi(y));
    // ADC3
    let s = hi(l) as u32 + lo(t1) as u32 + lo(t2) as u32;
    let cy = hi(s);
    l = with_hi(l, lo(s));
    let h = h.wrapping_add(hi(t1) as u32).wrapping_add(hi(t2) as u32).wrapping_add(cy as u32);
    (h, l)
}

/// Post Normalize. S does not participate.
fn post_normalize(z: &mut Ext) {
    if z.frac == 0 {
        panic!("IeeePack.PostNormalize: zero fraction");
    }
    while hi(z.frac) & HIDDEN_BIT == 0 {
        z.frac = lshift(z.frac);
        z.exp = z.exp.wrapping_sub(1);
    }
}

/// A positive count is a left shift, a negative one a right shift.
fn long_shift(z: u32, count: i32) -> u32 {
    let vl = z;
    let (xh, xl);
    match count {
        c if c <= -32 || c >= 32 => return 0,
        0 => return vl,
        16..=31 => {
            xh = bitshift(lo(vl), count - 16);
            xl = 0;
        }
        1..=15 => {
            xh = bitshift(hi(vl), count).wrapping_add(bitshift(lo(vl), count - 16));
            xl = bitshift(lo(vl), count);
        }
        -15..=-1 => {
            xh = bitshift(hi(vl), count);
            xl = bitshift(lo(vl), count).wrapping_add(bitshift(hi(vl), count + 16));
        }
        _ => {
            // (-32..-16]
            xh = 0;
            xl = bitshift(hi(vl), count + 16);
        }
    }
    mk(xh, xl)
}

/// Like LongShift, except that it keeps the sticky bits on the right, and
/// only shifts right.
fn denormalize(z: &mut Ext, count: i32) {
    if count > 0 {
        panic!("IeeePack.DeNormalize: positive count");
    }
    if count == 0 {
        return;
    }
    let count = -count;
    let s_mask = |n: i32| -> u16 { ((1u32 << n) - 1) as u16 };
    z.sticky = match count {
        16 => lo(z.frac) != 0,
        1..=15 => bit_on(lo(z.frac), s_mask(count)),
        17..=31 => lo(z.frac) != 0 || bit_on(hi(z.frac), s_mask(count - 16)),
        _ => z.frac != 0,
    };
    z.frac = long_shift(z.frac, -count);
}

/// Real.Negate.
pub fn negate(a: u32) -> u32 {
    if a == PLUS_ZERO {
        return PLUS_ZERO;
    }
    a ^ ((SIGN_BIT as u32) << 16)
}

/// Real.Abs.
pub fn abs(a: u32) -> u32 {
    if bit_on(hi(a), SIGN_BIT) {
        negate(a)
    } else {
        a
    }
}

/// Real.PairToReal with a fresh IeeePack state.
pub fn pair_to_real(fr: i32, exp10: i32) -> (u32, Option<ExceptionFlags>) { Ieee::default().pair_to_real(fr, exp10) }

#[cfg(test)]
mod tests {
    use super::*;

    fn p(fr: i32, e: i32) -> u32 { pair_to_real(fr, e).0 }

    #[test]
    fn exact_values() {
        assert_eq!(p(0, 0), 0);
        assert_eq!(p(1, 0), 1.0f32.to_bits());
        assert_eq!(p(2, 0), 2.0f32.to_bits());
        assert_eq!(p(10, 0), 10.0f32.to_bits());
        assert_eq!(p(15, -1), 1.5f32.to_bits());
        assert_eq!(p(25, -2), 0.25f32.to_bits());
        assert_eq!(p(1, 3), 1000.0f32.to_bits());
        assert_eq!(p(123456, 0), 123456.0f32.to_bits());
        assert_eq!(p(1, 10), 1e10f32.to_bits());
        assert_eq!(p(16777216, 0), 16777216.0f32.to_bits());
        assert_eq!(pair_to_real(1, 0).1, None);
    }

    #[test]
    fn rounding_positive() {
        // positive values round to nearest even, as IEEE does
        for &(fr, e) in &[(1, -1), (3, -1), (31416, -4), (16777217, 0), (16777219, 0), (123456789, 0), (271828, -5), (1, 20), (1, -20), (5, 38), (12, -39)] {
            let want = (fr as f64 * 10f64.powi(e)) as f32;
            assert_eq!(p(fr, e), want.to_bits(), "{fr}e{e}");
        }
    }

    #[test]
    fn negative_sign_rounding() {
        // Round complements GRS for a negative value (grs := 8-grs), so a
        // negative value is not always the negation of the positive one.
        assert_eq!(p(-1, 0), (-1.0f32).to_bits());
        // 15 * 10^-1 leaves only the sticky bit (GRS 1): a positive value is
        // exact, a negative one (GRS 7) rounds away from zero.
        assert_eq!(p(15, -1), 1.5f32.to_bits());
        assert_eq!(p(-15, -1), 0xBFC0_0001);
        // 2^24+1: GRS = 4 (a tie) both ways, and the even neighbour stays.
        assert_eq!(p(-16777217, 0), (-16777216.0f32).to_bits());
        assert_eq!(p(-16777219, 0), (-16777220.0f32).to_bits());
        // 2^25+3: GRS 6 becomes 2 for a negative value, so it rounds down.
        assert_eq!(p(33554435, 0), 33554436.0f32.to_bits());
        assert_eq!(p(-33554435, 0), (-33554432.0f32).to_bits());
    }

    #[test]
    fn exceptions() {
        let (r, sig) = pair_to_real(1, 39);
        assert_eq!(r, PLUS_INFINITY);
        assert_eq!(sig.map(|f| f & flag(exception::OVERFLOW) != 0), Some(true));
        let (r, sig) = pair_to_real(1, -50);
        assert_eq!(sig, None); // underflow and inexact do not trap
        assert_eq!(r, 0);
    }

    #[test]
    fn negate_abs_extended() {
        assert_eq!(negate(PLUS_ZERO), PLUS_ZERO);
        assert_eq!(negate(MINUS_ZERO), PLUS_ZERO);
        assert_eq!(negate(1.5f32.to_bits()), (-1.5f32).to_bits());
        assert_eq!(abs((-2.0f32).to_bits()), 2.0f32.to_bits());
        assert_eq!(abs(MINUS_ZERO), PLUS_ZERO);
        let mut s = Ieee::default();
        let e = s.real_to_extended(1.5f32.to_bits());
        assert_eq!(e, Extended { type_: number_type::NORMAL, sign: false, exp: 0, frac: 0xC000_0000 });
        assert_eq!(s.extended_to_real(e).0, 1.5f32.to_bits());
        assert_eq!(s.real_to_extended(0).type_, number_type::ZERO);
        assert_eq!(s.real_to_extended(PLUS_INFINITY).type_, number_type::INFINITY);
    }
}
