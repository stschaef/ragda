//! Mirrors `Agda.Termination.SparseMatrix`.
//!
//! Call matrices are very sparse — a recursive call typically relates each
//! argument to at most one parameter — so a matrix is a *sorted association
//! list* from `(row, col)` to a non-zero value.  Most operations are linear in
//! the number of non-zero elements; [`Matrix::transpose`] sorts, and so is
//! `n log n`; [`mul`] is the usual exception.
//!
//! # Deviation from the Haskell original
//!
//! * **The index type is monomorphic.**  Upstream is `Matrix i b` for any
//!   `Integral i`; every instantiation in the compiler is `Matrix Int _`
//!   (`Order.Mat`, `CallMatrix.mat` via `ArgumentIndex = Int`), and only the
//!   internal test suite ever uses `Matrix Integer`.  Making `i` generic in
//!   Rust would mean either a `num-traits` dependency or a hand-rolled
//!   `Integral` trait, for no call site.  [`Index`] is `u32`, not `i32`,
//!   because both `Size` fields and both `MIx` fields are non-negative in
//!   every upstream invariant (`sizeInvariant`, `mIxInvariant`); `u32` makes
//!   half of `matrixInvariant` unrepresentable rather than merely checked.
//!
//! * **List recursion becomes iteration.**  `blowUpSparseVec`,
//!   `toSparseRows`, `zipAssocWith` and `interAssocWith` are non-tail
//!   recursive over lists whose length is the number of non-zero entries —
//!   user-controlled, since it follows the arity of a function and the size
//!   of a mutual block.  Each is a `while` loop here.  No recursion in this
//!   module follows user data.
//!
//! * **`zipAssocWith`'s first two arguments are dropped.**  Upstream's
//!   signature takes `fs`/`gs`, "possibly more efficient version[s] of
//!   `mapMaybe (\(i,a) -> (i,) <$> f a)`", i.e. a manual inlining hint for
//!   GHC.  The only real caller, `unionAssocWith`, passes exactly that
//!   `mapMaybe`.  [`union_assoc_with`] is therefore the whole of
//!   `zipAssocWith` that this port needs.
//!
//! * **Pretty-printing is a plain [`std::fmt::Display`]**, not upstream's
//!   `Text.PrettyPrint.Boxes` column-aligned rendering.  No error message in
//!   this port renders a matrix yet; when one does, alignment belongs in the
//!   shared pretty-printer, not here.

use std::fmt;

use agda_utils::partial_ord::{Comparable, PartialOrdering, seq_po, POAny, POEQ, POGT, POLT};

use super::semiring::{HasZero, Semiring};

/// Matrix index type; see the module's deviation note.
pub type Index = u32;

/// Size of a matrix: `Agda.Termination.SparseMatrix.Size`.
///
/// Upstream's `sizeInvariant` (`rows >= 0 && cols >= 0`) holds by
/// construction: [`Index`] is unsigned.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Size {
    /// Number of rows.
    pub rows: Index,
    /// Number of columns.
    pub cols: Index,
}

impl Size {
    pub fn new(rows: Index, cols: Index) -> Size {
        Size { rows, cols }
    }

    /// `transpose` at `Size`.
    pub fn transpose(self) -> Size {
        Size { rows: self.cols, cols: self.rows }
    }
}

impl fmt::Display for Size {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Size {{rows = {}, cols = {}}}", self.rows, self.cols)
    }
}

/// Type of matrix indices (row, column): `Agda.Termination.SparseMatrix.MIx`.
///
/// Both are 1-based: `1 <= row <= rows`, `1 <= col <= cols`.  The lower half
/// of upstream's `mIxInvariant` (`>= 1`) is checked by [`Matrix::invariant`];
/// the `>= 0` half is unrepresentable.
///
/// The derived `Ord` is lexicographic on `(row, col)`, i.e. row-major, and
/// [`Matrix`] relies on that: its association list is sorted by this order,
/// which is what makes [`Matrix::to_sparse_rows`] a single pass.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MIx {
    /// Row index, `1 <= row <= rows`.
    pub row: Index,
    /// Column index, `1 <= col <= cols`.
    pub col: Index,
}

impl MIx {
    pub fn new(row: Index, col: Index) -> MIx {
        MIx { row, col }
    }

    /// `transpose` at `MIx`.
    pub fn transpose(self) -> MIx {
        MIx { row: self.col, col: self.row }
    }
}

/// Sparse matrices: `Agda.Termination.SparseMatrix.Matrix`.
///
/// An ordered association list from coordinates to non-zero values.  The
/// fields are private so that the two invariants — sorted-and-unique indices,
/// no stored zeros — can only be established through the constructors; see
/// [`Matrix::invariant`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Matrix<B> {
    size: Size,
    un_m: Vec<(MIx, B)>,
}

impl<B> Matrix<B> {
    /// `size`.
    pub fn size(&self) -> Size {
        self.size
    }

    /// `unM`.
    pub fn un_m(&self) -> &[(MIx, B)] {
        &self.un_m
    }

    /// `unM`, by value.
    pub fn into_un_m(self) -> Vec<(MIx, B)> {
        self.un_m
    }

    /// `square`.
    pub fn square(&self) -> bool {
        self.size.rows == self.size.cols
    }

    /// `isEmpty`: `True` iff the matrix has no entries *positions*, i.e. one
    /// of its dimensions is zero.  Note this is not "has no non-zero values".
    pub fn is_empty(&self) -> bool {
        self.size.rows == 0 || self.size.cols == 0
    }

    /// `supSize`: the size of the union of two matrices.
    pub fn sup_size<C>(&self, other: &Matrix<C>) -> Size {
        Size {
            rows: self.size.rows.max(other.size.rows),
            cols: self.size.cols.max(other.size.cols),
        }
    }

    /// `infSize`: the size of the intersection of two matrices.
    pub fn inf_size<C>(&self, other: &Matrix<C>) -> Size {
        Size {
            rows: self.size.rows.min(other.size.rows),
            cols: self.size.cols.min(other.size.cols),
        }
    }

    /// Number of stored (non-zero) entries.  Not upstream; used by the
    /// growth-curve measurements in [`super::call_graph`]'s tests.
    pub fn nonzeros(&self) -> usize {
        self.un_m.len()
    }
}

impl<B: HasZero> Matrix<B> {
    /// `Internal.Termination.SparseMatrix.matrixInvariant`, ported as a real
    /// method per `PORTING.md` ground rule 4: indices are lexicographically
    /// sorted with no duplicates, in bounds, and no stored value is zero.
    pub fn invariant(&self) -> bool {
        let mut previous: Option<MIx> = None;
        for (ix, b) in &self.un_m {
            if !(1 <= ix.row && ix.row <= self.size.rows && 1 <= ix.col && ix.col <= self.size.cols)
            {
                return false;
            }
            if b.is_zero() {
                return false;
            }
            if let Some(p) = previous {
                if !(p < *ix) {
                    return false;
                }
            }
            previous = Some(*ix);
        }
        true
    }

    /// `fromIndexList`: sorts and drops zeros.  `O(n log n)`.
    ///
    /// Upstream's precondition "indices are unique" is not checked there; it
    /// is checked here in debug builds, because a duplicated index silently
    /// changes the meaning of every later operation (the association list
    /// stops being a function).
    pub fn from_index_list(size: Size, entries: Vec<(MIx, B)>) -> Matrix<B> {
        let mut un_m: Vec<(MIx, B)> = entries.into_iter().filter(|(_, b)| !b.is_zero()).collect();
        un_m.sort_by_key(|(ix, _)| *ix);
        debug_assert!(
            un_m.windows(2).all(|w| w[0].0 < w[1].0),
            "Matrix::from_index_list: duplicate indices"
        );
        Matrix { size, un_m }
    }

    /// `fromLists`: build from a list of rows.
    ///
    /// Precondition: `rows.len() == size.rows` and every row has
    /// `size.cols` entries.  Extra entries are ignored, missing ones are
    /// treated as absent, exactly as upstream's `zip` does.
    pub fn from_lists(size: Size, rows: Vec<Vec<B>>) -> Matrix<B> {
        let mut entries = Vec::new();
        let mut values = rows.into_iter().flatten();
        'outer: for i in 1..=size.rows {
            for j in 1..=size.cols {
                match values.next() {
                    None => break 'outer,
                    Some(b) => entries.push((MIx::new(i, j), b)),
                }
            }
        }
        Matrix::from_index_list(size, entries)
    }

    /// `toLists`: `O(rows × cols)`.
    pub fn to_lists(&self) -> Vec<Vec<B>> {
        let empty_row: Vec<B> = vec![B::zero_element(); self.size.cols as usize];
        let rows: Vec<(Index, Vec<B>)> = self
            .to_sparse_rows()
            .into_iter()
            .map(|(i, row)| (i, blow_up_sparse_vec(B::zero_element(), self.size.cols, &row)))
            .collect();
        blow_up_sparse_vec(empty_row, self.size.rows, &rows)
    }

    /// `isSingleton`: `Some(b)` iff this is a 1×1 matrix holding `b`.
    pub fn is_singleton(&self) -> Option<B> {
        if self.size != Size::new(1, 1) {
            return None;
        }
        match self.un_m.as_slice() {
            [] => Some(B::zero_element()),
            [(_, b)] => Some(b.clone()),
            // Unrepresentable given the invariant: a 1×1 matrix has at most
            // one index.  Upstream is `__IMPOSSIBLE__` here.
            _ => {
                debug_assert!(false, "Matrix::is_singleton: 1x1 matrix with several entries");
                None
            }
        }
    }

    /// `diagonal`.  For a non-square matrix the diagonal has length
    /// `min rows cols`.  `O(n)`.
    pub fn diagonal(&self) -> Vec<B> {
        let sparse: Vec<(Index, B)> = self
            .un_m
            .iter()
            .filter(|(ix, _)| ix.row == ix.col)
            .map(|(ix, b)| (ix.row, b.clone()))
            .collect();
        blow_up_sparse_vec(B::zero_element(), self.size.rows.min(self.size.cols), &sparse)
    }

    /// `mapDiagonalNonZeros`: apply `f` to the non-zero diagonal entries.
    pub fn map_diagonal_non_zeros(&self, f: impl Fn(&B) -> B) -> Matrix<B> {
        self.map_non_zeros(|r, c, a| if r == c { f(a) } else { a.clone() })
    }

    /// `addColumn`: append a column of `x`.  Upstream is `__IMPOSSIBLE__`
    /// unless `x` is zero, since the sparse representation cannot store a
    /// non-zero column cheaply; here the non-zero case simply cannot be
    /// requested — there is no `x` parameter.
    pub fn add_column(mut self) -> Matrix<B> {
        self.size.cols += 1;
        self
    }

    /// `addRow`: append a row of zeros.  See [`Matrix::add_column`].
    pub fn add_row(mut self) -> Matrix<B> {
        self.size.rows += 1;
        self
    }
}

impl<B: Clone> Matrix<B> {
    /// `toSparseRows`: `O(n)`.  Only non-empty rows are generated.
    pub fn to_sparse_rows(&self) -> Vec<(Index, Vec<(Index, B)>)> {
        let mut out: Vec<(Index, Vec<(Index, B)>)> = Vec::new();
        let mut current: Option<(Index, Vec<(Index, B)>)> = None;
        for (ix, b) in &self.un_m {
            let same_row = matches!(&current, Some((i, _)) if *i == ix.row);
            if same_row {
                // `same_row` implies `current` is `Some`.
                current.as_mut().expect("same_row implies Some").1.push((ix.col, b.clone()));
            } else {
                if let Some(c) = current.take() {
                    out.push(c);
                }
                current = Some((ix.row, vec![(ix.col, b.clone())]));
            }
        }
        if let Some(c) = current {
            out.push(c);
        }
        out
    }

    /// `transpose`: `O(n log n)`.
    pub fn transpose(&self) -> Matrix<B> {
        let mut un_m: Vec<(MIx, B)> =
            self.un_m.iter().map(|(ix, b)| (ix.transpose(), b.clone())).collect();
        un_m.sort_by_key(|(ix, _)| *ix);
        Matrix { size: self.size.transpose(), un_m }
    }

    /// `mapNonZeros`: apply `f` to every stored element, dropping results
    /// that are zero.  `O(n)`.
    pub fn map_non_zeros<C: HasZero>(&self, f: impl Fn(Index, Index, &B) -> C) -> Matrix<C> {
        let un_m = self
            .un_m
            .iter()
            .filter_map(|(ix, a)| {
                let b = f(ix.row, ix.col, a);
                if b.is_zero() { None } else { Some((*ix, b)) }
            })
            .collect();
        Matrix { size: self.size, un_m }
    }
}

/// `blowUpSparseVec`: turn a sparse vector into a dense one of length `n` by
/// filling the gaps with `zero`.  `O(n)`.
///
/// Iterative; see the module's deviation note.
pub fn blow_up_sparse_vec<B: Clone>(zero: B, n: Index, sparse: &[(Index, B)]) -> Vec<B> {
    let mut out: Vec<B> = Vec::with_capacity(n as usize);
    let mut i: Index = 1;
    let mut k: usize = 0;
    while k < sparse.len() {
        let (j, b) = (&sparse[k].0, &sparse[k].1);
        // Upstream's `__IMPOSSIBLE__` guard: the sparse vector must be sorted
        // and within bounds.
        assert!(i <= *j && i <= n, "blow_up_sparse_vec: index {j} out of range for length {n}");
        if i == *j {
            out.push(b.clone());
            k += 1;
        } else {
            out.push(zero.clone());
        }
        i += 1;
    }
    while i <= n {
        out.push(zero.clone());
        i += 1;
    }
    out
}

/// `unionAssocWith`: pointwise combination of two sorted association lists,
/// keeping keys present in either.  `O(n1 + n2)`.
///
/// This is upstream's `zipAssocWith` specialised at its only instantiation;
/// see the module's deviation note.
pub fn union_assoc_with<K: Ord + Copy, A, B, C>(
    only_left: impl Fn(&A) -> Option<C>,
    only_right: impl Fn(&B) -> Option<C>,
    both: impl Fn(&A, &B) -> Option<C>,
    m1: &[(K, A)],
    m2: &[(K, B)],
) -> Vec<(K, C)> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < m1.len() && j < m2.len() {
        let (k1, k2) = (m1[i].0, m2[j].0);
        match k1.cmp(&k2) {
            std::cmp::Ordering::Less => {
                if let Some(c) = only_left(&m1[i].1) {
                    out.push((k1, c));
                }
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                if let Some(c) = only_right(&m2[j].1) {
                    out.push((k2, c));
                }
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                if let Some(c) = both(&m1[i].1, &m2[j].1) {
                    out.push((k1, c));
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < m1.len() {
        if let Some(c) = only_left(&m1[i].1) {
            out.push((m1[i].0, c));
        }
        i += 1;
    }
    while j < m2.len() {
        if let Some(c) = only_right(&m2[j].1) {
            out.push((m2[j].0, c));
        }
        j += 1;
    }
    out
}

/// `interAssocWith`: association-list intersection, `O(n1 + n2)`.
///
/// `inter_assoc_with f l l' = { (i, f a b) | (i,a) ∈ l and (i,b) ∈ l' }`.
/// May introduce zero elements if `f` can return zero for non-zero arguments;
/// that is upstream's behaviour and callers compensate.
pub fn inter_assoc_with<K: Ord + Copy, A>(
    f: impl Fn(&A, &A) -> A,
    m1: &[(K, A)],
    m2: &[(K, A)],
) -> Vec<(K, A)> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < m1.len() && j < m2.len() {
        match m1[i].0.cmp(&m2[j].0) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                out.push((m1[i].0, f(&m1[i].1, &m2[j].1)));
                i += 1;
                j += 1;
            }
        }
    }
    out
}

/// `zipMatrices`: general pointwise combination.  `O(n1 + n2)`.
///
/// The result has size `supSize m1 m2`; entries for which `is_zero` holds are
/// dropped.
pub fn zip_matrices<A, B, C>(
    only_left: impl Fn(&A) -> C,
    only_right: impl Fn(&B) -> C,
    both: impl Fn(&A, &B) -> C,
    is_zero: impl Fn(&C) -> bool,
    m1: &Matrix<A>,
    m2: &Matrix<B>,
) -> Matrix<C> {
    let drop0 = |c: C| if is_zero(&c) { None } else { Some(c) };
    let un_m = union_assoc_with(
        |a| drop0(only_left(a)),
        |b| drop0(only_right(b)),
        |a, b| drop0(both(a, b)),
        &m1.un_m,
        &m2.un_m,
    );
    Matrix { size: m1.sup_size(m2), un_m }
}

/// `add`: pointwise addition, `O(n1 + n2)`.  Result size is `supSize`.
pub fn add<A: HasZero>(plus: impl Fn(&A, &A) -> A, m1: &Matrix<A>, m2: &Matrix<A>) -> Matrix<A> {
    zip_matrices(A::clone, A::clone, plus, A::is_zero, m1, m2)
}

/// `intersectWith`: pointwise conjunction, `O(n1 + n2)`.  Result size is
/// `infSize`.
///
/// Note that, exactly as upstream, this does *not* drop zeros that `f`
/// introduces; [`Matrix::invariant`] can therefore fail on the result if `f`
/// maps two non-zero values to zero.
pub fn intersect_with<A: Clone>(
    f: impl Fn(&A, &A) -> A,
    m1: &Matrix<A>,
    m2: &Matrix<A>,
) -> Matrix<A> {
    Matrix { size: m1.inf_size(m2), un_m: inter_assoc_with(f, &m1.un_m, &m2.un_m) }
}

/// `mul`: matrix multiplication over the given [`Semiring`].
///
/// Given `m1 : r1 × c1` and `m2 : r2 × c2`, returns an `r1 × c2` matrix.  It
/// is *not* required that `c1 == r2`: the matrices are implicitly padded with
/// zeros, which for a sparse representation is a no-op.
///
/// `O(n1 + n2 log n2 + Σ_i Σ_j d(i,j))`, where `d(i,j)` is the larger of the
/// lengths of sparse row `i` of `m1` and sparse column `j` of `m2`.
pub fn mul<A: Clone + PartialEq>(
    semiring: &Semiring<'_, A>,
    m1: &Matrix<A>,
    m2: &Matrix<A>,
) -> Matrix<A> {
    let rows1 = m1.to_sparse_rows();
    let cols2 = m2.transpose().to_sparse_rows();
    let mut un_m = Vec::new();
    for (i, v) in &rows1 {
        for (j, w) in &cols2 {
            // `inner v w = foldl' plus zero $ map snd $ interAssocWith times v w`
            let mut acc = semiring.zero.clone();
            for (_, x) in inter_assoc_with(|a, b| (semiring.mul)(a, b), v, w) {
                acc = (semiring.add)(&acc, &x);
            }
            if acc != semiring.zero {
                un_m.push((MIx::new(*i, *j), acc));
            }
        }
    }
    // `rows1` is ascending in `i` and `cols2` ascending in `j`, so the list is
    // already in row-major order; no sort is needed.
    debug_assert!(un_m.windows(2).all(|w| w[0].0 < w[1].0));
    Matrix { size: Size::new(m1.size.rows, m2.size.cols), un_m }
}

/// Pointwise comparison.  Only matrices of the same dimension are comparable.
impl<A: Comparable + Clone> Comparable for Matrix<A> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        if self.size != other.size {
            return POAny;
        }
        // An element only in `self` is `Unknown` in `other`, so `self` has
        // strictly more information there: POGT.  Dually for `only_right`.
        // `POEQ` is the monoid unit of `seq_po` and so counts as the zero of
        // the result matrix.
        let z = zip_matrices(
            |_| POGT,
            |_| POLT,
            |a: &A, b: &A| a.comparable(b),
            |c: &PartialOrdering| *c == POEQ,
            self,
            other,
        );
        z.un_m.iter().fold(POEQ, |acc, (_, o)| seq_po(acc, *o))
    }
}

impl<B: HasZero + fmt::Display> fmt::Display for Matrix<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (n, row) in self.to_lists().into_iter().enumerate() {
            if n > 0 {
                writeln!(f)?;
            }
            let cells: Vec<String> = row.iter().map(|b| b.to_string()).collect();
            write!(f, "{}", cells.join(" "))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::termination::semiring::int_semiring;
    use crate::termination::tests_support::Rng;

    /// The matrix type used by the upstream tests: `type TM = Matrix Int Int`.
    type TM = Matrix<i32>;

    fn arb_matrix(rng: &mut Rng, size: Size) -> TM {
        let rows: Vec<Vec<i32>> = (0..size.rows)
            .map(|_| (0..size.cols).map(|_| rng.i64_in(-3, 3) as i32).collect())
            .collect();
        Matrix::from_lists(size, rows)
    }

    fn arb_size(rng: &mut Rng) -> Size {
        Size::new(rng.u32_below(5), rng.u32_below(5))
    }

    fn arb_tm(rng: &mut Rng) -> TM {
        let sz = arb_size(rng);
        arb_matrix(rng, sz)
    }

    /// `prop_Arbitrary_Matrix`: the generator produces well-formed matrices.
    #[test]
    fn generated_matrices_satisfy_the_matrix_invariant() {
        let mut rng = Rng::new(1);
        for _ in 0..1000 {
            let m = arb_tm(&mut rng);
            assert!(m.invariant(), "{m:?}");
        }
    }

    /// `prop_fromIndexList`: identity on well-formed sparse matrices.
    #[test]
    fn from_index_list_is_the_identity_on_well_formed_matrices() {
        let mut rng = Rng::new(2);
        for _ in 0..1000 {
            let m = arb_tm(&mut rng);
            assert_eq!(Matrix::from_index_list(m.size(), m.un_m().to_vec()), m);
        }
    }

    /// `prop_fromLists_toLists`: round trip.
    #[test]
    fn from_lists_after_to_lists_is_the_identity() {
        let mut rng = Rng::new(3);
        for _ in 0..1000 {
            let m = arb_tm(&mut rng);
            assert_eq!(Matrix::from_lists(m.size(), m.to_lists()), m);
        }
    }

    /// `prop_isSingleton`: any 1×1 matrix is a singleton.
    #[test]
    fn every_one_by_one_matrix_is_a_singleton() {
        for b in -3..=3i32 {
            let m: TM = Matrix::from_lists(Size::new(1, 1), vec![vec![b]]);
            assert_eq!(m.is_singleton(), Some(b));
        }
        let m: TM = Matrix::from_lists(Size::new(2, 1), vec![vec![1], vec![2]]);
        assert_eq!(m.is_singleton(), None);
    }

    /// `prop_diagonal`: the diagonal has length `min rows cols`.
    #[test]
    fn the_diagonal_has_length_min_rows_cols() {
        let mut rng = Rng::new(4);
        for _ in 0..1000 {
            let m = arb_tm(&mut rng);
            assert_eq!(m.diagonal().len(), m.size().rows.min(m.size().cols) as usize);
        }
    }

    /// `prop_transpose`: transposing twice is the identity.
    #[test]
    fn transposing_twice_is_the_identity() {
        let mut rng = Rng::new(5);
        for _ in 0..1000 {
            let m = arb_tm(&mut rng);
            let t = m.transpose();
            assert!(t.invariant());
            assert_eq!(m, t.transpose());
        }
    }

    /// `prop_toSparseRows`: agrees with the group-by specification.
    #[test]
    fn to_sparse_rows_agrees_with_its_specification() {
        let mut rng = Rng::new(6);
        for _ in 0..1000 {
            let m = arb_tm(&mut rng);
            // Specification: group the association list by row index.
            let mut spec: Vec<(Index, Vec<(Index, i32)>)> = Vec::new();
            for (ix, b) in m.un_m() {
                match spec.last_mut() {
                    Some((i, row)) if *i == ix.row => row.push((ix.col, *b)),
                    _ => spec.push((ix.row, vec![(ix.col, *b)])),
                }
            }
            assert_eq!(m.to_sparse_rows(), spec);
        }
    }

    /// `prop_addColumn` / `prop_addRow`.
    #[test]
    fn adding_a_zero_row_or_column_only_grows_the_size() {
        let mut rng = Rng::new(7);
        for _ in 0..500 {
            let m = arb_tm(&mut rng);
            let c = m.clone().add_column();
            assert!(c.invariant());
            let trimmed: Vec<Vec<i32>> =
                c.to_lists().into_iter().map(|mut r| { r.pop(); r }).collect();
            assert_eq!(trimmed, m.to_lists());

            let r = m.clone().add_row();
            assert!(r.invariant());
            let mut rows = r.to_lists();
            rows.pop();
            assert_eq!(rows, m.to_lists());
        }
    }

    /// `prop_zipMatrices_correct`: agrees with the naive merge.
    #[test]
    fn zip_matrices_agrees_with_the_naive_merge() {
        fn naive(m1: &TM, m2: &TM) -> TM {
            let mut merged: Vec<(MIx, i32)> = Vec::new();
            let (mut i, mut j) = (0usize, 0usize);
            let (l, r) = (m1.un_m(), m2.un_m());
            while i < l.len() && j < r.len() {
                match l[i].0.cmp(&r[j].0) {
                    std::cmp::Ordering::Less => {
                        if l[i].1 != 0 {
                            merged.push(l[i]);
                        }
                        i += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        if r[j].1 != 0 {
                            merged.push(r[j]);
                        }
                        j += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        let c = l[i].1 + r[j].1;
                        if c != 0 {
                            merged.push((l[i].0, c));
                        }
                        i += 1;
                        j += 1;
                    }
                }
            }
            merged.extend(l[i..].iter().filter(|(_, b)| *b != 0).copied());
            merged.extend(r[j..].iter().filter(|(_, b)| *b != 0).copied());
            Matrix { size: m1.sup_size(m2), un_m: merged }
        }
        let mut rng = Rng::new(8);
        for _ in 0..1000 {
            let (m1, m2) = (arb_tm(&mut rng), arb_tm(&mut rng));
            assert_eq!(add(|a: &i32, b: &i32| a + b, &m1, &m2), naive(&m1, &m2));
        }
    }

    /// `prop_add`: addition is well-defined, associative and commutative.
    #[test]
    fn addition_is_associative_commutative_and_size_preserving() {
        let mut rng = Rng::new(9);
        let plus = |a: &i32, b: &i32| a + b;
        for _ in 0..500 {
            let sz = arb_size(&mut rng);
            let (m1, m2, m3) =
                (arb_matrix(&mut rng, sz), arb_matrix(&mut rng, sz), arb_matrix(&mut rng, sz));
            assert_eq!(add(plus, &add(plus, &m1, &m2), &m3), add(plus, &m1, &add(plus, &m2, &m3)));
            assert_eq!(add(plus, &m1, &m2), add(plus, &m2, &m1));
            let m = add(plus, &m1, &m2);
            assert!(m.invariant());
            assert_eq!(m.size(), m1.size());
        }
    }

    /// `prop_mul`: multiplication is well-defined and associative.
    #[test]
    fn multiplication_is_associative_and_well_sized() {
        let mut rng = Rng::new(10);
        let s = int_semiring();
        for _ in 0..500 {
            let sz = arb_size(&mut rng);
            let (c2, c3) = (rng.u32_below(4), rng.u32_below(4));
            let m1 = arb_matrix(&mut rng, sz);
            let m2 = arb_matrix(&mut rng, Size::new(sz.cols, c2));
            let m3 = arb_matrix(&mut rng, Size::new(c2, c3));
            let left = mul(&s, &mul(&s, &m1, &m2), &m3);
            let right = mul(&s, &m1, &mul(&s, &m2, &m3));
            assert_eq!(left, right, "associativity of mul");
            let m = mul(&s, &m1, &m2);
            assert!(m.invariant());
            assert_eq!(m.size(), Size::new(sz.rows, c2));
        }
    }

    /// `prop_interAssocWith_correct` (upstream's `no_tested_` property,
    /// enabled here): the linear merge agrees with the quadratic definition.
    #[test]
    fn inter_assoc_with_agrees_with_its_quadratic_specification() {
        let mut rng = Rng::new(11);
        for _ in 0..1000 {
            let mut l: Vec<(u32, i32)> =
                (0..rng.u32_below(8)).map(|_| (rng.u32_below(10), rng.i64_in(-5, 5) as i32)).collect();
            let mut r: Vec<(u32, i32)> =
                (0..rng.u32_below(8)).map(|_| (rng.u32_below(10), rng.i64_in(-5, 5) as i32)).collect();
            l.sort_by_key(|(k, _)| *k);
            l.dedup_by_key(|(k, _)| *k);
            r.sort_by_key(|(k, _)| *k);
            r.dedup_by_key(|(k, _)| *k);
            let spec: Vec<(u32, i32)> = l
                .iter()
                .flat_map(|(i, a)| r.iter().filter(move |(j, _)| i == j).map(move |(_, b)| (*i, a * b)))
                .collect();
            assert_eq!(inter_assoc_with(|a: &i32, b: &i32| a * b, &l, &r), spec);
        }
    }

    #[test]
    fn multiplication_pads_mismatched_inner_dimensions_with_zeros() {
        // `c1 /= r2` is allowed; the shorter side is implicitly zero.
        let s = int_semiring();
        let m1: TM = Matrix::from_lists(Size::new(1, 3), vec![vec![1, 2, 3]]);
        let m2: TM = Matrix::from_lists(Size::new(2, 1), vec![vec![10], vec![20]]);
        let m = mul(&s, &m1, &m2);
        assert_eq!(m.size(), Size::new(1, 1));
        // Row 1 of m1 is [1, 2, 3]; column 1 of m2 is [10, 20] padded with a
        // zero, so the product is 1*10 + 2*20 + 3*0.
        assert_eq!(m.to_lists(), vec![vec![10 + 2 * 20]]);
    }

    #[test]
    fn display_renders_the_dense_matrix() {
        let m: TM = Matrix::from_lists(Size::new(2, 2), vec![vec![1, 0], vec![0, 2]]);
        assert_eq!(m.to_string(), "1 0\n0 2");
    }
}
