//! `--features subst-stats` with `RAGDA_SUBST_STATS=1`: how much of what
//! eager substitution builds is ever looked at, an upper
//! bound on what lazy substitution can save.
//!
//! Every top-level eager substitution ([`crate::substitute::apply_subst_term`]
//! entered at depth 0) records the scratch index range it allocated, under
//! the calling site's [`Site`].  Every node read through the arena's single
//! read point ([`super::Terms::raw_node`]) while **no** substitution is
//! running marks its index.  When the range is reclaimed (truncation,
//! reclamation, collection) or at exit, the range is tallied: built nodes,
//! and nodes read at least once after the substitution returned.  A read
//! by another substitution does not count, because a lazy one would not
//! have made it.
//!
//! Without the feature this is a zero-sized no-op.

/// The main calling sites, plus everything else.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Site {
    Other = 0,
    BuildGet,
    MachineQuote,
    FinishDone,
    OnFace,
    RecordKit,
}

const SITES: [&str; 6] = ["other", "Build::get", "Machine::quote", "finish_done", "compare_term_on_face", "record_kit"];

#[cfg(feature = "subst-stats")]
mod imp {
    use super::*;
    use std::cell::{Cell, RefCell};

    thread_local! {
        static SITE: Cell<u8> = const { Cell::new(0) };
    }

    /// Attribute top-level substitutions to `s` until the guard drops.
    pub struct SiteGuard(u8);
    impl Drop for SiteGuard {
        fn drop(&mut self) {
            SITE.with(|c| c.set(self.0));
        }
    }
    pub fn site(s: Site) -> SiteGuard {
        SiteGuard(SITE.with(|c| c.replace(s as u8)))
    }

    #[derive(Default)]
    pub struct SubstStats {
        on: bool,
        read: RefCell<Vec<u64>>,
        /// `(site, start, end)` logical scratch node ranges.
        ranges: Vec<(u8, u32, u32)>,
        open: Option<(u8, u32)>,
        built: [u64; 6],
        used: [u64; 6],
        calls: [u64; 6],
        collections: u64,
    }

    impl SubstStats {
        pub fn new() -> SubstStats {
            let mut s = SubstStats::default();
            s.on = std::env::var_os("RAGDA_SUBST_STATS").is_some();
            s
        }
        #[inline]
        pub fn mark_read(&self, idx: u32, in_subst: bool) {
            if !self.on || in_subst {
                return;
            }
            let mut r = self.read.borrow_mut();
            let w = (idx / 64) as usize;
            if w >= r.len() {
                r.resize(w + 1, 0);
            }
            r[w] |= 1 << (idx % 64);
        }
        pub fn begin(&mut self, hw: u32) {
            if self.on && self.open.is_none() {
                self.open = Some((SITE.with(|c| c.get()), hw));
            }
        }
        pub fn end(&mut self, hw: u32) {
            if let Some((s, start)) = self.open.take() {
                self.calls[s as usize] += 1;
                if hw > start {
                    self.ranges.push((s, start, hw));
                }
            }
        }
        /// Tally and forget everything at or above `m`.
        pub fn cut(&mut self, m: u32, compaction: bool) {
            if !self.on {
                return;
            }
            if compaction {
                self.collections += 1;
            }
            let mut r = self.read.borrow_mut();
            let mut keep = Vec::with_capacity(self.ranges.len());
            for &(s, a, b) in &self.ranges {
                if b <= m {
                    keep.push((s, a, b));
                    continue;
                }
                let lo = a.max(m);
                for i in lo..b {
                    self.built[s as usize] += 1;
                    let w = (i / 64) as usize;
                    if w < r.len() && r[w] & (1 << (i % 64)) != 0 {
                        self.used[s as usize] += 1;
                    }
                }
                if a < m {
                    keep.push((s, a, m));
                }
            }
            self.ranges = keep;
            let w = (m / 64) as usize;
            if w < r.len() {
                r[w] &= (1u64 << (m % 64)).wrapping_sub(1);
                r.truncate(w + 1);
            }
        }
    }

    impl Drop for SubstStats {
        fn drop(&mut self) {
            if !self.on {
                return;
            }
            self.cut(0, false);
            let (tb, tu): (u64, u64) = (self.built.iter().sum(), self.used.iter().sum());
            eprintln!("[subst-stats] site calls built read never-read%  (collections={})", self.collections);
            for k in 0..6 {
                if self.calls[k] == 0 {
                    continue;
                }
                let pct = if self.built[k] == 0 { 0.0 } else { 100.0 * (self.built[k] - self.used[k]) as f64 / self.built[k] as f64 };
                eprintln!("[subst-stats] {} {} {} {} {:.1}", SITES[k], self.calls[k], self.built[k], self.used[k], pct);
            }
            let pct = if tb == 0 { 0.0 } else { 100.0 * (tb - tu) as f64 / tb as f64 };
            eprintln!("[subst-stats] total {} {} {} {:.1}", self.calls.iter().sum::<u64>(), tb, tu, pct);
        }
    }
}

#[cfg(not(feature = "subst-stats"))]
mod imp {
    use super::*;
    pub struct SiteGuard;
    #[inline(always)]
    pub fn site(_: Site) -> SiteGuard {
        SiteGuard
    }
    #[derive(Default)]
    pub struct SubstStats;
    impl SubstStats {
        #[inline(always)]
        pub fn new() -> SubstStats {
            SubstStats
        }
        #[inline(always)]
        pub fn mark_read(&self, _: u32, _: bool) {}
        #[inline(always)]
        pub fn begin(&mut self, _: u32) {}
        #[inline(always)]
        pub fn end(&mut self, _: u32) {}
        #[inline(always)]
        pub fn cut(&mut self, _: u32, _: bool) {}
    }
    const _: [&str; 6] = SITES;
}

pub use imp::{site, SiteGuard, SubstStats};
