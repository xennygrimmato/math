//! Spaces of quadratic forms modulo affine functions over F2, i.e. spaces of alternating
//! bilinear forms on F2^n (n <= 6), and their quadratic complexity MC_q.
//!
//! A form is a bit mask over the pairs (i,j), i<j, in lexicographic order: bit p(i,j) is the
//! coefficient of x_i x_j.  A space T is given by a list of masks; `rref` is its canonical
//! basis.  MC_q(T) = least k such that T lies in the span of k forms of rank 2 (products of
//! two linear forms, modulo affine functions).

use std::collections::HashMap;

pub const MAXN: usize = 6;

pub struct Geo {
    pub n: usize,
    pub np: usize,
    pub pairs: Vec<(usize, usize)>,
    /// rank (as an alternating matrix: 0, 2, 4 or 6) of every form
    pub rank: Vec<u8>,
    /// all forms of rank 2, increasing
    pub rank2: Vec<u16>,
    /// restr[L][p] = restriction of the form x_i x_j (pair p) to the hyperplane ker L,
    /// as a form in n-1 variables (coordinates: see `ker_basis`)
    pub restr: Vec<Vec<u16>>,
}

pub fn pair_list(n: usize) -> Vec<(usize, usize)> {
    let mut v = vec![];
    for i in 0..n {
        for j in (i + 1)..n {
            v.push((i, j));
        }
    }
    v
}

pub fn form_rank(n: usize, pairs: &[(usize, usize)], mask: u32) -> u8 {
    let mut rows = [0u32; 16];
    for (p, &(i, j)) in pairs.iter().enumerate() {
        if (mask >> p) & 1 == 1 {
            rows[i] |= 1 << j;
            rows[j] |= 1 << i;
        }
    }
    let mut r = 0usize;
    for c in 0..n {
        let mut piv = None;
        for i in r..n {
            if (rows[i] >> c) & 1 == 1 {
                piv = Some(i);
                break;
            }
        }
        if let Some(i) = piv {
            rows.swap(r, i);
            for l in 0..n {
                if l != r && (rows[l] >> c) & 1 == 1 {
                    rows[l] ^= rows[r];
                }
            }
            r += 1;
        }
    }
    r as u8
}

/// Basis b_0..b_{n-2} of ker L = {x : L.x = 0}: with p the lowest set bit of L, the vectors
/// e_i + L_i e_p for i != p, in increasing order of i.
pub fn ker_basis(n: usize, l: u32) -> Vec<u32> {
    let p = l.trailing_zeros() as usize;
    let mut b = vec![];
    for i in 0..n {
        if i != p {
            b.push((1u32 << i) | if (l >> i) & 1 == 1 { 1 << p } else { 0 });
        }
    }
    b
}

impl Geo {
    pub fn new(n: usize) -> Geo {
        let pairs = pair_list(n);
        let np = pairs.len();
        let mut rank = vec![0u8; 1 << np];
        let mut rank2 = vec![];
        for m in 0..(1u32 << np) {
            rank[m as usize] = form_rank(n, &pairs, m);
            if rank[m as usize] == 2 {
                rank2.push(m as u16);
            }
        }
        let mut restr = vec![vec![]; 1 << n];
        if n >= 1 {
            let sub = pair_list(n - 1);
            for l in 1..(1u32 << n) {
                let b = ker_basis(n, l);
                let mut tab = vec![0u16; np];
                for (p, &(i, j)) in pairs.iter().enumerate() {
                    let mut m = 0u16;
                    for (q, &(a, c)) in sub.iter().enumerate() {
                        let v = ((b[a] >> i) & (b[c] >> j) & 1) ^ ((b[a] >> j) & (b[c] >> i) & 1);
                        if v == 1 {
                            m |= 1 << q;
                        }
                    }
                    tab[p] = m;
                }
                restr[l as usize] = tab;
            }
        }
        Geo { n, np, pairs, rank, rank2, restr }
    }

    pub fn restrict(&self, t: &[u16], l: usize) -> Vec<u16> {
        let tab = &self.restr[l];
        let mut out = Vec::with_capacity(t.len());
        for &f in t {
            let mut m = 0u16;
            let mut g = f;
            while g != 0 {
                let p = g.trailing_zeros() as usize;
                m ^= tab[p];
                g &= g - 1;
            }
            out.push(m);
        }
        rref(&out)
    }
}

/// Canonical basis: fully reduced echelon form, pivot = highest set bit, sorted decreasing.
pub fn rref(v: &[u16]) -> Vec<u16> {
    let mut b: Vec<u16> = Vec::with_capacity(v.len());
    for &x0 in v {
        let mut x = x0;
        for &y in &b {
            let hb = 15 - y.leading_zeros();
            if (x >> hb) & 1 == 1 {
                x ^= y;
            }
        }
        if x != 0 {
            let hb = 15 - x.leading_zeros();
            for y in b.iter_mut() {
                if (*y >> hb) & 1 == 1 {
                    *y ^= x;
                }
            }
            b.push(x);
        }
    }
    b.sort_unstable_by(|a, c| c.cmp(a));
    b
}

/// Small fully reduced echelon basis of u16 vectors (pivot = highest bit).
#[derive(Clone, Copy)]
pub struct SEch {
    pub v: [u16; 16],
    pub len: usize,
}
impl SEch {
    pub fn new() -> SEch {
        SEch { v: [0; 16], len: 0 }
    }
    #[inline]
    pub fn reduce(&self, mut x: u16) -> u16 {
        for i in 0..self.len {
            let y = self.v[i];
            let hb = 15 - y.leading_zeros();
            if (x >> hb) & 1 == 1 {
                x ^= y;
            }
        }
        x
    }
    #[inline]
    pub fn insert(&mut self, x: u16) -> bool {
        let x = self.reduce(x);
        if x == 0 {
            return false;
        }
        let hb = 15 - x.leading_zeros();
        for i in 0..self.len {
            if (self.v[i] >> hb) & 1 == 1 {
                self.v[i] ^= x;
            }
        }
        self.v[self.len] = x;
        self.len += 1;
        true
    }
}

pub fn span_elems(b: &[u16]) -> Vec<u16> {
    let mut e = vec![0u16];
    for &x in b {
        let l = e.len();
        for i in 0..l {
            let y = e[i] ^ x;
            e.push(y);
        }
    }
    e
}

pub struct Solver {
    pub geos: Vec<Geo>,
    memo: Vec<HashMap<Vec<u16>, u8>>,
    /// number of (helper set) leaves examined, for reporting
    pub work: u64,
}

impl Solver {
    pub fn new(maxn: usize) -> Solver {
        assert!(maxn <= MAXN);
        Solver { geos: (0..=maxn).map(Geo::new).collect(), memo: (0..=maxn).map(|_| HashMap::new()).collect(), work: 0 }
    }

    /// Is there a set of h rank-2 forms r_1..r_h such that W = T + <r_1..r_h> has dimension
    /// m + h and is spanned by its rank-2 elements?  (Then MC_q(T) <= m + h; and MC_q(T) = m + h
    /// if no such set exists for h - 1.)  Returns the helpers.
    pub fn try_h(&mut self, n: usize, t: &[u16], h: usize) -> Option<Vec<u16>> {
        let geo = &self.geos[n];
        let m = t.len();
        let elems = span_elems(t);
        let mut ech = SEch::new();
        for &x in t {
            ech.insert(x);
        }
        if h == 0 {
            let mut e = SEch::new();
            for &w in &elems {
                if geo.rank[w as usize] == 2 {
                    e.insert(w);
                }
            }
            return if e.len == m { Some(vec![]) } else { None };
        }
        let mut chosen = vec![];
        let mut work = 0u64;
        let ok = Self::rec(geo, &elems, &ech, 0, h, m + h, &mut chosen, &mut work);
        self.work += work;
        if ok {
            Some(chosen)
        } else {
            None
        }
    }

    fn rec(geo: &Geo, elems: &[u16], ech: &SEch, start: usize, left: usize, target: usize, chosen: &mut Vec<u16>, work: &mut u64) -> bool {
        let r2 = &geo.rank2;
        if left == 1 {
            let mut e = SEch::new();
            for &w in elems {
                if geo.rank[w as usize] == 2 {
                    e.insert(w);
                }
            }
            for idx in start..r2.len() {
                let r = r2[idx];
                if ech.reduce(r) == 0 {
                    continue;
                }
                *work += 1;
                let mut e2 = e;
                for &w in elems {
                    let x = w ^ r;
                    if geo.rank[x as usize] == 2 && e2.insert(x) && e2.len == target {
                        chosen.push(r);
                        return true;
                    }
                }
            }
            return false;
        }
        for idx in start..r2.len() {
            let r = r2[idx];
            if ech.reduce(r) == 0 {
                continue;
            }
            let mut el2 = Vec::with_capacity(elems.len() * 2);
            el2.extend_from_slice(elems);
            for &w in elems {
                el2.push(w ^ r);
            }
            let mut ech2 = *ech;
            ech2.insert(r);
            chosen.push(r);
            if Self::rec(geo, &el2, &ech2, idx + 1, left - 1, target, chosen, work) {
                return true;
            }
            chosen.pop();
        }
        false
    }

    /// MC_q of the space spanned by t (forms in n variables).
    pub fn mcq(&mut self, n: usize, t: &[u16]) -> u8 {
        let t = rref(t);
        let m = t.len();
        if m == 0 {
            return 0;
        }
        if let Some(&v) = self.memo[n].get(&t) {
            return v;
        }
        let mut h = 0;
        loop {
            if self.try_h(n, &t, h).is_some() {
                break;
            }
            h += 1;
        }
        let v = (m + h) as u8;
        self.memo[n].insert(t, v);
        v
    }

    /// r[L] = MC_q(T restricted to ker L) for L = 1..2^n-1 (r[0] unused).
    pub fn restr_vals(&mut self, n: usize, t: &[u16]) -> Vec<u8> {
        let mut r = vec![0u8; 1 << n];
        for l in 1..(1usize << n) {
            let tl = self.geos[n].restrict(t, l);
            r[l] = self.mcq(n - 1, &tl);
        }
        r
    }

    /// Lower bound on MC(T), valid if MC = MC_q for all spaces in n-1 variables:
    /// max(dim T, 1 + min over planes P of linear forms of max_{L in P\0} MC_q(T|ker L)).
    pub fn lb(&mut self, n: usize, t: &[u16]) -> (u8, Vec<u8>) {
        let t = rref(t);
        let r = self.restr_vals(n, &t);
        let mut best = u8::MAX;
        for a in 1..(1usize << n) {
            for b in (a + 1)..(1usize << n) {
                if (a ^ b) > b {
                    let v = r[a].max(r[b]).max(r[a ^ b]);
                    if v < best {
                        best = v;
                    }
                }
            }
        }
        ((t.len() as u8).max(1 + best), r)
    }
}

/// Planes P (as pairs a<b<a^b of linear forms) with max_{L in P\0} r[L] <= bound.
pub fn viable_planes(n: usize, r: &[u8], bound: u8) -> Vec<(u8, u8)> {
    let mut v = vec![];
    for a in 1..(1usize << n) {
        for b in (a + 1)..(1usize << n) {
            if (a ^ b) > b && r[a] <= bound && r[b] <= bound && r[a ^ b] <= bound {
                v.push((a as u8, b as u8));
            }
        }
    }
    v
}

pub fn all_planes(n: usize) -> Vec<(u8, u8)> {
    let mut v = vec![];
    for a in 1..(1usize << n) {
        for b in (a + 1)..(1usize << n) {
            if (a ^ b) > b {
                v.push((a as u8, b as u8));
            }
        }
    }
    v
}

/// Orthogonal complement of span(t) in F2^np for the standard dot product on coefficient vectors.
pub fn complement(np: usize, t: &[u16]) -> Vec<u16> {
    let b = rref(t);
    // solve b_i . x = 0: pivots (highest bits) are distinct; free coordinates = non-pivots
    let piv: Vec<usize> = b.iter().map(|y| (15 - y.leading_zeros()) as usize).collect();
    let mut out = vec![];
    for c in 0..np {
        if piv.contains(&c) {
            continue;
        }
        // x has bit c, and at pivot p_i the bit b_i[c] (so that b_i . x = b_i[p_i] x[p_i] + b_i[c] = 0)
        let mut x = 1u16 << c;
        for (i, &p) in piv.iter().enumerate() {
            if (b[i] >> c) & 1 == 1 {
                x |= 1 << p;
            }
        }
        out.push(x);
    }
    for &y in &b {
        for &x in &out {
            assert_eq!((y & x).count_ones() & 1, 0);
        }
    }
    rref(&out)
}

pub fn fmt_space(t: &[u16]) -> String {
    t.iter().map(|x| format!("{:x}", x)).collect::<Vec<_>>().join(",")
}
pub fn parse_space(s: &str) -> Vec<u16> {
    s.split(',').filter(|x| !x.is_empty()).map(|x| u16::from_str_radix(x, 16).unwrap()).collect()
}
/// human-readable form: x0x1+x2x3
pub fn fmt_form(n: usize, f: u16) -> String {
    let pairs = pair_list(n);
    let mut s = vec![];
    for (p, &(i, j)) in pairs.iter().enumerate() {
        if (f >> p) & 1 == 1 {
            s.push(format!("x{}x{}", i, j));
        }
    }
    if s.is_empty() {
        "0".into()
    } else {
        s.join("+")
    }
}
