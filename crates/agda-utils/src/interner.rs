//! A global string interner.
//!
//! Agda's Haskell sources pass `String`s (linked lists of `Char`!) around for
//! every identifier, re-comparing them character by character on every scope
//! lookup.  We intern once and compare `u32`s afterwards, which is the single
//! largest constant-factor win available in the front end.
//!
//! Interned strings are leaked deliberately: the set of identifiers seen during
//! one run of the type checker is bounded by the source text, and never
//! reclaiming them lets [`resolve`] hand out `&'static str` without keeping the
//! table locked.

use rustc_hash::FxHashMap;
use std::sync::RwLock;
use std::sync::OnceLock;

/// An interned string.  Cheap to copy, hash and compare.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Symbol(u32);

impl Symbol {
    /// The raw index, for use as a dense table key.
    #[inline]
    pub const fn index(self) -> u32 {
        self.0
    }

    /// Rebuild a symbol from [`Symbol::index`].
    ///
    /// # Safety note
    /// This is memory-safe for any input, but a value that was never produced
    /// by [`intern`] will panic when resolved.
    #[inline]
    pub const fn from_index(i: u32) -> Self {
        Symbol(i)
    }

    /// The text this symbol stands for.
    #[inline]
    pub fn as_str(self) -> &'static str {
        resolve(self)
    }

    #[inline]
    pub fn len(self) -> usize {
        self.as_str().len()
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.as_str().is_empty()
    }
}

struct Interner {
    map: FxHashMap<&'static str, Symbol>,
    vec: Vec<&'static str>,
}

fn interner() -> &'static RwLock<Interner> {
    static INTERNER: OnceLock<RwLock<Interner>> = OnceLock::new();
    INTERNER.get_or_init(|| {
        RwLock::new(Interner {
            map: FxHashMap::default(),
            vec: Vec::with_capacity(1024),
        })
    })
}

/// `log2` of the symbols per [`TABLE`] chunk.
const CHUNK_BITS: u32 = 12;
const CHUNK: usize = 1 << CHUNK_BITS;
/// How many chunks [`TABLE`] has: room for 16M symbols; any beyond are
/// resolved through the lock.
const CHUNKS: usize = 1 << 12;

/// The interned strings again, by symbol, each slot written once: what
/// [`resolve`] reads, without a lock.  Under `-j` every worker thread
/// resolves symbols all the time, and even a read of the `RwLock` writes its
/// reader count, one cache line every thread contends for.
static TABLE: [OnceLock<Box<[OnceLock<&'static str>]>>; CHUNKS] = [const { OnceLock::new() }; CHUNKS];

thread_local! {
    /// This thread's answers so far, for the same reason as [`TABLE`]: a hit
    /// takes no lock.  A string is only ever interned to one symbol, so a
    /// remembered answer stays right.
    static LOCAL: std::cell::RefCell<FxHashMap<&'static str, Symbol>> =
        std::cell::RefCell::new(FxHashMap::default());
}

fn table_slot(i: usize) -> Option<&'static OnceLock<&'static str>> {
    TABLE.get(i >> CHUNK_BITS)?.get()?.get(i & (CHUNK - 1))
}

/// Intern `s`, returning a symbol equal to any previous interning of the same
/// text.
pub fn intern(s: &str) -> Symbol {
    if let Some(sym) = LOCAL.with(|l| l.borrow().get(s).copied()) {
        return sym;
    }
    let sym = intern_shared(s);
    let text = resolve(sym);
    LOCAL.with(|l| l.borrow_mut().insert(text, sym));
    sym
}

fn intern_shared(s: &str) -> Symbol {
    {
        let guard = interner().read().unwrap();
        if let Some(&sym) = guard.map.get(s) {
            return sym;
        }
    }
    let mut guard = interner().write().unwrap();
    // Re-check: another thread may have won the race for the write lock.
    if let Some(&sym) = guard.map.get(s) {
        return sym;
    }
    let leaked: &'static str = Box::leak(s.to_owned().into_boxed_str());
    let i = guard.vec.len();
    let sym = Symbol(u32::try_from(i).expect("interner overflow"));
    guard.vec.push(leaked);
    guard.map.insert(leaked, sym);
    // Before the symbol is handed out, so that whoever holds it finds it.
    if let Some(chunk) = TABLE.get(i >> CHUNK_BITS) {
        let chunk = chunk.get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect());
        let _ = chunk[i & (CHUNK - 1)].set(leaked);
    }
    sym
}

/// The text behind a symbol.
///
/// Panics if `sym` did not come from [`intern`].
pub fn resolve(sym: Symbol) -> &'static str {
    if let Some(s) = table_slot(sym.0 as usize).and_then(OnceLock::get) {
        return s;
    }
    let guard = interner().read().unwrap();
    guard.vec[sym.0 as usize]
}

/// Run `f` on the text behind `sym`.  Equivalent to `f(resolve(sym))`; kept as
/// a separate entry point so callers reading many symbols in a row can be
/// changed to take the lock once if that ever shows up in a profile.
#[inline]
pub fn with_resolved<R>(sym: Symbol, f: impl FnOnce(&str) -> R) -> R {
    f(resolve(sym))
}

impl std::fmt::Display for Symbol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::fmt::Debug for Symbol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

impl From<&str> for Symbol {
    fn from(s: &str) -> Self {
        intern(s)
    }
}

impl From<&String> for Symbol {
    fn from(s: &String) -> Self {
        intern(s)
    }
}

impl From<String> for Symbol {
    fn from(s: String) -> Self {
        intern(&s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interning_is_stable_and_injective() {
        let a = intern("Set");
        let b = intern("Set");
        let c = intern("Prop");
        assert_eq!(a, b);
        assert_ne!(a, c);
        assert_eq!(a.as_str(), "Set");
        assert_eq!(c.as_str(), "Prop");
    }

    #[test]
    fn symbol_is_word_sized() {
        assert_eq!(std::mem::size_of::<Symbol>(), 4);
        assert_eq!(std::mem::size_of::<Option<Symbol>>(), 8);
    }
}
