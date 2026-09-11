//! TEMPORARY diagnostic instrumentation. Not part of the port. Delete before
//! shipping. Enabled only when `RAGDA_PROBE` is set in the environment.
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

pub static TOTAL: AtomicU64 = AtomicU64::new(0);

static SITES: OnceLock<Mutex<HashMap<(&'static str, u32), u64>>> = OnceLock::new();
static ON: OnceLock<bool> = OnceLock::new();
static STARTED: AtomicBool = AtomicBool::new(false);

#[inline]
pub fn enabled() -> bool {
    *ON.get_or_init(|| std::env::var_os("RAGDA_PROBE").is_some())
}

fn sites() -> &'static Mutex<HashMap<(&'static str, u32), u64>> {
    SITES.get_or_init(|| Mutex::new(HashMap::new()))
}

pub fn hit(loc: &'static std::panic::Location<'static>) {
    if !enabled() {
        return;
    }
    TOTAL.fetch_add(1, Ordering::Relaxed);
    if let Ok(mut m) = sites().lock() {
        *m.entry((loc.file(), loc.line())).or_insert(0) += 1;
    }
    start_watchdog();
}

pub fn count(name: &'static str) {
    if !enabled() {
        return;
    }
    if let Ok(mut m) = sites().lock() {
        *m.entry((name, 0)).or_insert(0) += 1;
    }
    start_watchdog();
}

fn start_watchdog() {
    if STARTED.swap(true, Ordering::Relaxed) {
        return;
    }
    std::thread::spawn(|| loop {
        std::thread::sleep(std::time::Duration::from_secs(3));
        dump();
    });
}

pub fn dump() {
    let Ok(m) = sites().lock() else { return };
    let mut v: Vec<_> = m.iter().map(|(k, c)| (*c, *k)).collect();
    v.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    eprintln!("---- probe: total alloc {} ----", TOTAL.load(Ordering::Relaxed));
    for (c, (f, l)) in v.into_iter().take(25) {
        if l == 0 {
            eprintln!("{c:>12}  {f}");
        } else {
            eprintln!("{c:>12}  {f}:{l}");
        }
    }
}
