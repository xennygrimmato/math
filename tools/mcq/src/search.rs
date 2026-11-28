//! Exact search for XOR-AND circuits with k AND gates computing a set of Boolean functions.
//!
//! The algorithm is the one of tools/mc222/src/main.rs (see tools/mc222/README.md, sections 1-3,
//! for the model and for the proofs of the reductions N1, N2); the code below is a port of its
//! `Ech`, `reducer_classes`, `helper_successors` and `dfs` to truth tables of W 64-bit words
//! (W = 1 for n <= 6 inputs, W = 4 for n <= 8), with the list of first gates passed in by the
//! caller.  A circuit state is the space S = span{1, x_1..x_n, g_1..g_j} of truth tables; a gate
//! adds the product of two elements of S.  Failed states are memoised by their exact canonical
//! basis modulo affine functions.

use std::collections::{HashMap, HashSet};

pub type V<const W: usize> = [u64; W];

#[inline]
fn vx<const W: usize>(a: &V<W>, b: &V<W>) -> V<W> {
    let mut r = [0u64; W];
    for i in 0..W {
        r[i] = a[i] ^ b[i];
    }
    r
}
#[inline]
fn vxa<const W: usize>(a: &mut V<W>, b: &V<W>) {
    for i in 0..W {
        a[i] ^= b[i];
    }
}
#[inline]
pub fn vand<const W: usize>(a: &V<W>, b: &V<W>) -> V<W> {
    let mut r = [0u64; W];
    for i in 0..W {
        r[i] = a[i] & b[i];
    }
    r
}
#[inline]
fn iz<const W: usize>(a: &V<W>) -> bool {
    let mut o = 0u64;
    for i in 0..W {
        o |= a[i];
    }
    o == 0
}
#[inline]
fn bit<const W: usize>(a: &V<W>, p: usize) -> bool {
    (a[p >> 6] >> (p & 63)) & 1 == 1
}
#[inline]
fn low<const W: usize>(a: &V<W>) -> usize {
    for i in 0..W {
        if a[i] != 0 {
            return i * 64 + a[i].trailing_zeros() as usize;
        }
    }
    64 * W
}

/// Fully reduced echelon basis (pivot = lowest set bit); each vector carries a tag.
#[derive(Clone)]
pub struct Ech<const W: usize> {
    v: Vec<V<W>>,
    piv: Vec<usize>,
    tag: Vec<u64>,
}
impl<const W: usize> Ech<W> {
    pub fn new() -> Self {
        Ech { v: vec![], piv: vec![], tag: vec![] }
    }
    #[inline]
    pub fn reduce(&self, mut w: V<W>, mut t: u64) -> (V<W>, u64) {
        for i in 0..self.v.len() {
            if bit(&w, self.piv[i]) {
                vxa(&mut w, &self.v[i]);
                t ^= self.tag[i];
            }
        }
        (w, t)
    }
    pub fn insert(&mut self, w: V<W>, t: u64) -> bool {
        let (w, t) = self.reduce(w, t);
        if iz(&w) {
            return false;
        }
        let p = low(&w);
        for i in 0..self.v.len() {
            if bit(&self.v[i], p) {
                vxa(&mut self.v[i], &w);
                self.tag[i] ^= t;
            }
        }
        self.v.push(w);
        self.piv.push(p);
        self.tag.push(t);
        true
    }
    pub fn dim(&self) -> usize {
        self.v.len()
    }
}

pub fn var<const W: usize>(n: usize, k: usize) -> V<W> {
    let mut r = [0u64; W];
    for p in 0..(1usize << n) {
        if (p >> k) & 1 == 1 {
            r[p >> 6] |= 1 << (p & 63);
        }
    }
    r
}
pub fn one<const W: usize>(n: usize) -> V<W> {
    let mut r = [0u64; W];
    for p in 0..(1usize << n) {
        r[p >> 6] |= 1 << (p & 63);
    }
    r
}
pub fn affine_basis<const W: usize>(n: usize) -> Vec<V<W>> {
    let mut g = vec![one(n)];
    for k in 0..n {
        g.push(var(n, k));
    }
    g
}
/// truth table of a sum of monomials; a monomial is a list of variable indices (empty = 1)
pub fn poly<const W: usize>(n: usize, monos: &[Vec<usize>]) -> V<W> {
    let mut r = [0u64; W];
    for m in monos {
        let mut t = one::<W>(n);
        for &i in m {
            t = vand(&t, &var(n, i));
        }
        vxa(&mut r, &t);
    }
    r
}

pub struct Ctx<const W: usize> {
    pub n: usize,
    pub targets: Vec<V<W>>,
    pub k: usize,
    ea: Ech<W>,
    memo: HashSet<Vec<V<W>>>,
    pub states: u64,
    pub helpers: u64,
    /// stop after this many states (0 = no limit); `aborted` is set if the limit was hit
    pub limit: u64,
    pub aborted: bool,
    /// greedy reducers (Lemma G of README.md): if some product of two elements of S lies in
    /// (S+T) \ S, take it and do not branch.  false = the plain exhaustive search of tools/mc222.
    pub greedy: bool,
    /// finder mode (incomplete, for finding circuits only): when the last helper is chosen,
    /// only helpers h are tried for which another product of two elements of the current S is
    /// congruent to h modulo S+T but not modulo S (so that a reducer follows immediately).
    pub finder: bool,
}

impl<const W: usize> Ctx<W> {
    pub fn new(n: usize, targets: Vec<V<W>>, k: usize) -> Self {
        assert!((1usize << n) <= 64 * W);
        let mut ea = Ech::new();
        for g in affine_basis::<W>(n) {
            ea.insert(g, 0);
        }
        {
            let mut e = ea.clone();
            for t in &targets {
                assert!(e.insert(*t, 0), "targets dependent modulo affine functions");
            }
        }
        Ctx { n, targets, k, ea, memo: HashSet::new(), states: 0, helpers: 0, limit: 0, aborted: false, greedy: false, finder: false }
    }

    fn canon(&self, gens: &[V<W>]) -> Vec<V<W>> {
        let mut e = Ech::new();
        for g in &gens[self.n + 1..] {
            let (r, _) = self.ea.reduce(*g, 0);
            e.insert(r, 0);
        }
        let mut idx: Vec<usize> = (0..e.dim()).collect();
        idx.sort_by_key(|&i| e.piv[i]);
        idx.iter().map(|&i| e.v[i]).collect()
    }

    /// All classes t in ((S+T)/S) \ {0} such that some product u*v (u,v in S) lies in S + t.
    /// With first_only the scan stops at the first class found.
    fn reducer_classes(&self, gens: &[V<W>], est: &Ech<W>, rem: usize, first_only: bool) -> Vec<(u64, u64, u64)> {
        let m = gens.len() - 1;
        assert!(m <= 24);
        let z = [0u64; W];
        let mut p: Vec<Vec<(V<W>, u64)>> = vec![vec![(z, 0); m]; m];
        for j in 0..m {
            for i in 0..m {
                p[j][i] = est.reduce(vand(&gens[1 + j], &gens[1 + i]), 0);
            }
        }
        let full = (1u64 << rem) - 1;
        let mut reached: Vec<Option<(u64, u64)>> = vec![None; 1 << rem];
        let mut cnt = 0u64;
        let mut rows: Vec<(V<W>, u64)> = vec![(z, 0); m];
        let mut u = 0u64;
        let mut lv = [z; 24];
        let mut lp = [0usize; 24];
        let mut lt = [0u64; 24];
        let mut lm = [0u64; 24];
        for s in 1u64..(1u64 << m) {
            let j = s.trailing_zeros() as usize;
            u ^= 1 << j;
            for i in 0..m {
                vxa(&mut rows[i].0, &p[j][i].0);
                rows[i].1 ^= p[j][i].1;
            }
            let mut c = 0usize;
            let mut kt: Vec<(u64, u64)> = vec![];
            for i in 0..m {
                let (mut w, mut t) = rows[i];
                let mut mask = 1u64 << i;
                for l in 0..c {
                    if bit(&w, lp[l]) {
                        vxa(&mut w, &lv[l]);
                        t ^= lt[l];
                        mask ^= lm[l];
                    }
                }
                if iz(&w) {
                    for &(kt0, km) in &kt {
                        let pv = kt0.trailing_zeros();
                        if (t >> pv) & 1 == 1 {
                            t ^= kt0;
                            mask ^= km;
                        }
                    }
                    if t != 0 {
                        kt.push((t, mask));
                    }
                } else {
                    lv[c] = w;
                    lp[c] = low(&w);
                    lt[c] = t;
                    lm[c] = mask;
                    c += 1;
                }
            }
            if !kt.is_empty() {
                for comb in 1u64..(1u64 << kt.len()) {
                    let mut t = 0;
                    let mut vm = 0;
                    for (b, &(kt0, km)) in kt.iter().enumerate() {
                        if (comb >> b) & 1 == 1 {
                            t ^= kt0;
                            vm ^= km;
                        }
                    }
                    if reached[t as usize].is_none() {
                        reached[t as usize] = Some((u << 1, vm << 1));
                        cnt += 1;
                    }
                }
                if cnt == full || (first_only && cnt > 0) {
                    break;
                }
            }
        }
        (1..=full).filter_map(|t| reached[t as usize].map(|(a, b)| (t, a, b))).collect()
    }

    /// All products u*v (u,v in S) with u*v not in S+T, one witness per distinct space S+<u*v>.
    fn helper_successors(&self, gens: &[V<W>], es: &Ech<W>, est: &Ech<W>, only_multi: bool) -> Vec<(u64, u64)> {
        let m = gens.len() - 1;
        let z = [0u64; W];
        let mut q: Vec<Vec<V<W>>> = vec![vec![z; m]; m];
        for j in 0..m {
            for i in 0..m {
                q[j][i] = es.reduce(vand(&gens[1 + j], &gens[1 + i]), 0).0;
            }
        }
        let mut found: HashMap<V<W>, (u64, u64)> = HashMap::new();
        let mut ru: Vec<V<W>> = vec![z; m];
        let mut rv: Vec<V<W>> = vec![z; 1 << m];
        let mut u = 0u64;
        for s in 1u64..(1u64 << m) {
            let j = s.trailing_zeros() as usize;
            u ^= 1 << j;
            for i in 0..m {
                vxa(&mut ru[i], &q[j][i]);
            }
            for v in 1usize..(1usize << m) {
                let lb = v.trailing_zeros() as usize;
                rv[v] = vx(&rv[v & (v - 1)], &ru[lb]);
            }
            for v in (u as usize + 1)..(1usize << m) {
                if (u as usize ^ v) <= v {
                    continue;
                }
                let r = rv[v];
                if iz(&r) {
                    continue;
                }
                if found.contains_key(&r) {
                    continue;
                }
                let (r2, _) = est.reduce(r, 0);
                if iz(&r2) {
                    continue; // lands in S+T: a reducer, handled separately
                }
                found.insert(r, (u << 1, (v as u64) << 1));
            }
        }
        let mut out: Vec<(V<W>, (u64, u64))> = found.into_iter().collect();
        out.sort();
        if only_multi {
            // group the residues modulo S by their class modulo S+T; keep one helper per class
            // that contains at least two residues
            let mut cls: HashMap<V<W>, (usize, (u64, u64))> = HashMap::new();
            for (r, w) in &out {
                let c = est.reduce(*r, 0).0;
                let e = cls.entry(c).or_insert((0, *w));
                e.0 += 1;
            }
            let mut v: Vec<(V<W>, (u64, u64))> = cls.into_iter().filter(|(_, (n, _))| *n >= 2).map(|(c, (_, w))| (c, w)).collect();
            v.sort();
            return v.into_iter().map(|x| x.1).collect();
        }
        out.into_iter().map(|x| x.1).collect()
    }

    pub fn comb(gens: &[V<W>], mask: u64) -> V<W> {
        let mut r = [0u64; W];
        for (i, g) in gens.iter().enumerate() {
            if (mask >> i) & 1 == 1 {
                vxa(&mut r, g);
            }
        }
        r
    }

    /// Depth-first search.  gens = [1, x_1..x_n, g_1..g_j]; gates[i] = (u mask, v mask).
    pub fn dfs(&mut self, gens: &mut Vec<V<W>>, gates: &mut Vec<(u64, u64)>) -> bool {
        if self.aborted {
            return false;
        }
        let b = self.k - gates.len();
        let mut es = Ech::new();
        for (i, g) in gens.iter().enumerate() {
            assert!(es.insert(*g, 1 << i), "dependent generator");
        }
        let mut est = Ech::new();
        for g in gens.iter() {
            est.insert(*g, 0);
        }
        let mut rem = 0usize;
        for t in &self.targets {
            if est.insert(*t, 1 << rem) {
                rem += 1;
            }
        }
        if rem == 0 {
            return true;
        }
        if rem > b {
            return false;
        }
        let key = self.canon(gens);
        if self.memo.contains(&key) {
            return false;
        }
        self.states += 1;
        if self.limit > 0 && self.states > self.limit {
            self.aborted = true;
            return false;
        }
        if self.greedy {
            if let Some(&(_t, um, vm)) = self.reducer_classes(gens, &est, rem, true).first() {
                let g = vand(&Self::comb(gens, um), &Self::comb(gens, vm));
                gens.push(g);
                gates.push((um, vm));
                if self.dfs(gens, gates) {
                    return true;
                }
                gens.pop();
                gates.pop();
                if !self.aborted {
                    if self.memo.len() > 1_500_000 {
                        self.memo.clear();
                    }
                    self.memo.insert(key);
                }
                return false;
            }
        }
        for (_t, um, vm) in self.reducer_classes(gens, &est, rem, false) {
            let g = vand(&Self::comb(gens, um), &Self::comb(gens, vm));
            gens.push(g);
            gates.push((um, vm));
            if self.dfs(gens, gates) {
                return true;
            }
            gens.pop();
            gates.pop();
        }
        if rem < b {
            let hs = self.helper_successors(gens, &es, &est, self.finder && b == rem + 1);
            self.helpers += hs.len() as u64;
            for (um, vm) in hs {
                let g = vand(&Self::comb(gens, um), &Self::comb(gens, vm));
                gens.push(g);
                gates.push((um, vm));
                if self.dfs(gens, gates) {
                    return true;
                }
                gens.pop();
                gates.pop();
            }
        }
        if self.aborted {
            return false;
        }
        if self.memo.len() > 1_500_000 {
            self.memo.clear(); // only a cache of failed states; clearing is sound
        }
        self.memo.insert(key);
        false
    }

    /// Search with the first gate ranging over `roots` (planes of linear forms, as mask pairs).
    /// Returns the circuit (generators, gates) if one with k gates exists.
    pub fn run(&mut self, roots: &[(u8, u8)]) -> Option<(Vec<V<W>>, Vec<(u64, u64)>)> {
        let n = self.n;
        if self.targets.is_empty() {
            return Some((affine_basis(n), vec![]));
        }
        if self.k == 0 {
            return None;
        }
        let aff = affine_basis::<W>(n);
        for &(a, b) in roots {
            let lf = |l: u8| {
                let mut v = [0u64; W];
                for kk in 0..n {
                    if (l >> kk) & 1 == 1 {
                        vxa(&mut v, &aff[1 + kk]);
                    }
                }
                v
            };
            let mut gens = aff.clone();
            gens.push(vand(&lf(a), &lf(b)));
            let mut gates = vec![((a as u64) << 1, (b as u64) << 1)];
            if self.dfs(&mut gens, &mut gates) {
                return Some((gens, gates));
            }
            if self.aborted {
                return None;
            }
        }
        None
    }
}

/// Circuit file in the format of tools/mc222 (G/O lines), plus T lines defining the targets.
pub fn circuit_text<const W: usize>(name: &str, n: usize, targets: &[V<W>], tspecs: &[String], gens: &[V<W>], gates: &[(u64, u64)]) -> String {
    let mut es = Ech::new();
    for (i, g) in gens.iter().enumerate() {
        es.insert(*g, 1 << i);
    }
    let lst = |m: u64| -> String { (0..64).filter(|i| (m >> i) & 1 == 1).map(|i| i.to_string()).collect::<Vec<_>>().join(" ") };
    let mut s = String::new();
    s += &format!("# problem {} n={} ands={}\n", name, n, gates.len());
    s += "# generator indices: 0 = constant 1, 1..n = inputs x0..x(n-1), n+1+i = gate i\n";
    for (i, sp) in tspecs.iter().enumerate() {
        s += &format!("T t{} {}\n", i, sp);
    }
    for (u, v) in gates {
        s += &format!("G {} | {}\n", lst(*u), lst(*v));
    }
    for (i, t) in targets.iter().enumerate() {
        let (r, m) = es.reduce(*t, 0);
        assert!(iz(&r));
        s += &format!("O t{} {}\n", i, lst(m));
    }
    s
}
