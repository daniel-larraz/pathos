//! Strings of Unicode code points, as `util/string.cpp` in Ethos.

use std::fmt::Write;
use std::sync::atomic::{AtomicU32, Ordering};

/// The default maximum code point, as SMT-LIB version 2.6 has it: the first
/// three planes of Unicode (`String::defaultMaxCodePoint` in Ethos).
pub const DEFAULT_MAX_CODE_POINT: u32 = 0x2FFFF;
/// The largest value the maximum code point may be set to, the largest
/// Unicode code point.
pub const MAX_MAX_CODE_POINT: u32 = 0x10FFFF;
/// The smallest value it may be set to: every 7-bit ASCII character is
/// representable, as printable characters appear unescaped in literals.
pub const MIN_MAX_CODE_POINT: u32 = 0x7F;

/// The maximum code point of string characters (`--max-code-point`). Set once,
/// before any string is built, as Ethos sets `String::s_maxCodePoint`.
static MAX_CODE_POINT: AtomicU32 = AtomicU32::new(DEFAULT_MAX_CODE_POINT);

/// The maximum code point of string characters.
pub fn max_code_point() -> u32 {
    MAX_CODE_POINT.load(Ordering::Relaxed)
}

/// The number of code points a string character can take: `0`, ...,
/// `num_codes() - 1`.
pub fn num_codes() -> u32 {
    max_code_point() + 1
}

/// Sets the maximum code point; false, and nothing set, outside
/// [`MIN_MAX_CODE_POINT`], [`MAX_MAX_CODE_POINT`].
pub fn set_max_code_point(m: u32) -> bool {
    if !(MIN_MAX_CODE_POINT..=MAX_MAX_CODE_POINT).contains(&m) {
        return false;
    }
    MAX_CODE_POINT.store(m, Ordering::Relaxed);
    true
}

/// The most hexadecimal digits an escape `\u{...}` may have: 5, or the number
/// of digits of the maximum code point if that is more.
fn max_esc_digits() -> usize {
    let mut n = 0;
    let mut m = max_code_point();
    while m > 0 {
        n += 1;
        m >>= 4;
    }
    n.max(5)
}

/// A string literal: a sequence of code points below [`num_codes`].
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct EoString(Vec<u32>);

fn is_hex_digit(c: char) -> bool {
    c.is_ascii_hexdigit()
}

/// Adds a character of the text to the string. Unless `keep_all`, one
/// outside printable ASCII (a raw tab, line feed or carriage return in a
/// literal, or any byte from 128 up) is dropped, as in Ethos, whose
/// `addCharToInternal` builds an error message for it and then discards it:
/// so `pathos-eo` reads `"a<tab>b"` as `"ab"`. With `keep_all`, which
/// `pathos` uses, every character is kept as its code point, as logos and
/// SMT-LIB 2.6 do: a raw tab is the code point 9.
fn add_char(c: char, out: &mut Vec<u32>, keep_all: bool) {
    let code = u32::from(c);
    if keep_all || (32..=127).contains(&code) {
        out.push(code);
    }
}

impl EoString {
    pub fn from_code_points(v: Vec<u32>) -> EoString {
        EoString(v)
    }

    /// Converts text to a string. With `use_escapes`, the SMT-LIB escape
    /// sequences `폒d1d0` and `\u{d0}` to `\u{d4d3d2d1d0}` denote single
    /// code points; malformed or out-of-range sequences are kept verbatim.
    pub fn parse(s: &str, use_escapes: bool) -> EoString {
        EoString::parse_with(s, use_escapes, false)
    }

    /// As [`EoString::parse`], but every character of `s` is kept, as logos
    /// keeps it: none is dropped for being outside printable ASCII. `s` is
    /// text, not bytes: whoever has the bytes decodes them first (logos
    /// reads its input as UTF-8). A character is kept whatever its code
    /// point, as in logos; only an escape sequence is held to the maximum
    /// code point.
    pub fn parse_keeping_all(s: &str, use_escapes: bool) -> EoString {
        EoString::parse_with(s, use_escapes, true)
    }

    fn parse_with(s: &str, use_escapes: bool, keep_all: bool) -> EoString {
        let add = |c: char, out: &mut Vec<u32>| add_char(c, out, keep_all);
        let chars: Vec<char> = s.chars().collect();
        let mut out = Vec::with_capacity(chars.len());
        let mut i = 0;
        while i < chars.len() {
            let mut si = chars[i];
            if si != '\\' || !use_escapes {
                add(si, &mut out);
                i += 1;
                continue;
            }
            // The characters read so far, in case this is not an escape.
            let mut non_esc = Vec::new();
            add(si, &mut non_esc);
            i += 1;
            let mut is_escape = true;
            let mut hex = String::new();
            if i >= chars.len() || chars[i] != 'u' {
                is_escape = false;
            } else {
                add(chars[i], &mut non_esc);
                i += 1;
                let mut is_start = true;
                let mut is_end = false;
                let mut has_brace = false;
                while i < chars.len() {
                    si = chars[i];
                    if is_start {
                        is_start = false;
                        if si == '{' {
                            has_brace = true;
                            add(si, &mut non_esc);
                            i += 1;
                            continue;
                        }
                    } else if si == '}' {
                        // only ends an escape opened by a brace, with a digit
                        is_escape = has_brace && !hex.is_empty();
                        is_end = true;
                        add(si, &mut non_esc);
                        i += 1;
                        break;
                    }
                    if !is_hex_digit(si) {
                        is_escape = false;
                        break;
                    }
                    hex.push(si);
                    add(si, &mut non_esc);
                    i += 1;
                    if !has_brace && hex.len() == 4 {
                        is_end = true;
                        break;
                    } else if has_brace && hex.len() > max_esc_digits() {
                        is_escape = false;
                        break;
                    }
                }
                if !is_end {
                    is_escape = false;
                }
            }
            if is_escape {
                match u32::from_str_radix(&hex, 16) {
                    Ok(val) if val < num_codes() => out.push(val),
                    _ => is_escape = false,
                }
            }
            if !is_escape {
                out.extend_from_slice(&non_esc);
            }
        }
        EoString(out)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn code_points(&self) -> &[u32] {
        &self.0
    }

    pub fn concat(&self, other: &EoString) -> EoString {
        let mut v = self.0.clone();
        v.extend_from_slice(&other.0);
        EoString(v)
    }

    /// The first position at which `y` occurs, if any.
    pub fn find(&self, y: &EoString) -> Option<usize> {
        if self.len() < y.len() {
            return None;
        }
        if y.is_empty() {
            return Some(0);
        }
        self.0.windows(y.len()).position(|w| w == y.0.as_slice())
    }

    /// The substring of `len` code points starting at `start`. Requires
    /// `start + len <= self.len()`.
    pub fn substr(&self, start: usize, len: usize) -> EoString {
        EoString(self.0[start..start + len].to_vec())
    }
}

impl std::fmt::Display for EoString {
    /// Printable ASCII is printed as is, except the backslash; everything
    /// else is printed as `\u{<hex>}`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for &c in &self.0 {
            if (32..=126).contains(&c) && c != u32::from(b'\\') {
                f.write_char(char::from_u32(c).unwrap_or('?'))?;
            } else {
                write!(f, "\\u{{{c:x}}}")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roundtrip(s: &str) -> String {
        EoString::parse(s, true).to_string()
    }

    #[test]
    fn escapes() {
        assert_eq!(EoString::parse("\\u{41}", true).code_points(), &[0x41]);
        assert_eq!(
            EoString::parse("\\u0041b", true).code_points(),
            &[0x41, 0x62]
        );
        assert_eq!(
            EoString::parse("\\u{2ffff}", true).code_points(),
            &[0x2ffff]
        );
        // out of range: kept verbatim
        assert_eq!(roundtrip("\\u{30000}"), "\\u{5c}u{30000}");
        // malformed
        assert_eq!(roundtrip("\\u{}"), "\\u{5c}u{}");
        assert_eq!(roundtrip("\\u12"), "\\u{5c}u12");
        assert_eq!(roundtrip("\\x"), "\\u{5c}x");
        assert_eq!(roundtrip("a\\"), "a\\u{5c}");
        assert_eq!(roundtrip("\\u{a}"), "\\u{a}");
    }

    #[test]
    fn printing_is_stable() {
        for s in ["abc", "\\u{5c}u{30000}", "\\u{7f}", "\\u{1}x"] {
            assert_eq!(roundtrip(&roundtrip(s)), roundtrip(s));
        }
    }

    #[test]
    fn unprintable_input_is_dropped() {
        assert_eq!(EoString::parse("a\tb\nc", true).to_string(), "abc");
    }

    #[test]
    fn unprintable_input_is_kept_when_asked() {
        let s = EoString::parse_keeping_all("a\tb\nc\r\u{e9}", true);
        assert_eq!(s.code_points(), &[0x61, 9, 0x62, 10, 0x63, 13, 0xe9]);
        // escapes are read as before, and a raw character equals its escape
        assert_eq!(
            EoString::parse_keeping_all("a\\u{9}b", true),
            EoString::parse_keeping_all("a\tb", true)
        );
        // a malformed escape is kept verbatim, its raw characters too
        assert_eq!(
            EoString::parse_keeping_all("\\u{\t}", true).code_points(),
            &[0x5c, 0x75, 0x7b, 9, 0x7d]
        );
        // a raw character above the maximum code point is kept, as in logos
        assert_eq!(
            EoString::parse_keeping_all("\u{10ffff}", false).code_points(),
            &[0x10ffff]
        );
    }

    #[test]
    fn find_and_substr() {
        let s = EoString::parse("hello", false);
        assert_eq!(s.find(&EoString::parse("ll", false)), Some(2));
        assert_eq!(s.find(&EoString::parse("", false)), Some(0));
        assert_eq!(s.find(&EoString::parse("z", false)), None);
        assert_eq!(s.substr(1, 3).to_string(), "ell");
    }
}
