// Width-generic copy of the exact search of src/main.rs (README.md §3), for n <= 12 inputs.
// This file is include!d into modules that define `const W: usize` (words per truth table,
// W = max(1, 2^n / 64)).  The algorithm is the one of src/main.rs line for line; what changes
// is: truth tables have 64*W bits, linear forms are u16 masks, and the problems are defined in
// problems.rs (also include!d).  See README_formats.md.

use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

pub type V = [u64; W];
pub const Z: V = [0; W];
pub const NB: usize = 64 * W;

#[inline]
pub fn vx(a: &V, b: &V) -> V {
    let mut r = *a;
    for i in 0..W {
        r[i] ^= b[i];
    }
    r
}
#[inline]
pub fn vxa(a: &mut V, b: &V) {
    for i in 0..W {
        a[i] ^= b[i];
    }
}
#[inline]
pub fn vand(a: &V, b: &V) -> V {
    let mut r = *a;
    for i in 0..W {
        r[i] &= b[i];
    }
    r
}
#[inline]
pub fn iz(a: &V) -> bool {
    a.iter().all(|&x| x == 0)
}
#[inline]
pub fn bit(a: &V, p: usize) -> bool {
    (a[p >> 6] >> (p & 63)) & 1 == 1
}
#[inline]
pub fn low(a: &V) -> usize {
    for i in 0..W {
        if a[i] != 0 {
            return i * 64 + a[i].trailing_zeros() as usize;
        }
    }
    NB
}

#[derive(Clone)]
pub struct Ech {
    pub v: Vec<V>,
    pub piv: Vec<usize>,
    pub tag: Vec<u64>,
}
impl Ech {
    pub fn new() -> Self {
        Ech { v: vec![], piv: vec![], tag: vec![] }
    }
    #[inline]
    pub fn reduce(&self, mut w: V, mut t: u64) -> (V, u64) {
        for i in 0..self.v.len() {
            if bit(&w, self.piv[i]) {
                vxa(&mut w, &self.v[i]);
                t ^= self.tag[i];
            }
        }
        (w, t)
    }
    pub fn insert(&mut self, w: V, t: u64) -> bool {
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

pub fn var(k: usize) -> V {
    let mut r = Z;
    for p in 0..NB {
        if (p >> k) & 1 == 1 {
            r[p >> 6] |= 1 << (p & 63);
        }
    }
    r
}
pub fn one(n: usize) -> V {
    let mut r = Z;
    for p in 0..(1usize << n) {
        r[p >> 6] |= 1 << (p & 63);
    }
    r
}
pub fn quad(n: usize, terms: &[(usize, usize)]) -> V {
    let mut r = Z;
    for &(i, j) in terms {
        vxa(&mut r, &vand(&var(i), &var(j)));
    }
    vand(&r, &one(n))
}

pub struct Problem {
    pub name: String,
    pub n: usize,
    pub targets: Vec<V>,
    pub tnames: Vec<String>,
    pub sym: Vec<Vec<u16>>,
}

include!("problems.rs");

pub fn compose(f: &V, cols: &[u16], n: usize) -> V {
    let mut r = Z;
    for p in 0..(1usize << n) {
        let mut q = 0usize;
        for k in 0..n {
            if (p >> k) & 1 == 1 {
                q ^= cols[k] as usize;
            }
        }
        if bit(f, q) {
            r[p >> 6] |= 1 << (p & 63);
        }
    }
    r
}

pub fn affine_basis(n: usize) -> Vec<V> {
    let mut g = vec![one(n)];
    for k in 0..n {
        g.push(vand(&var(k), &one(n)));
    }
    g
}

pub fn check_symmetry(pr: &Problem) {
    let mut e = Ech::new();
    for g in affine_basis(pr.n).iter().chain(pr.targets.iter()) {
        e.insert(*g, 0);
    }
    for cols in &pr.sym {
        let mut img: HashSet<usize> = HashSet::new();
        for x in 0..(1usize << pr.n) {
            let mut q = 0usize;
            for k in 0..pr.n {
                if (x >> k) & 1 == 1 {
                    q ^= cols[k] as usize;
                }
            }
            img.insert(q);
        }
        assert_eq!(img.len(), 1 << pr.n, "symmetry not invertible");
        for t in &pr.targets {
            let (r, _) = e.reduce(compose(t, cols, pr.n), 0);
            assert!(iz(&r), "symmetry does not preserve span(A+T)");
        }
    }
}

pub fn canon_plane(a: u16, b: u16) -> (u16, u16) {
    let mut t = [a, b, a ^ b];
    t.sort();
    (t[0], t[1])
}
fn trl(cols: &[u16], l: u16, n: usize) -> u16 {
    let mut r = 0u16;
    for k in 0..n {
        if (l & cols[k]).count_ones() & 1 == 1 {
            r |= 1 << k;
        }
    }
    r
}
pub fn plane_orbits(pr: &Problem) -> Vec<((u16, u16), usize)> {
    let n = pr.n;
    let lim = 1u32 << n;
    let mut total = 0usize;
    let mut seen: HashSet<(u16, u16)> = HashSet::new();
    let mut reps = vec![];
    for a in 1..lim {
        for b in (a + 1)..lim {
            if (a ^ b) <= b {
                continue;
            }
            total += 1;
            let p = (a as u16, b as u16);
            if seen.contains(&p) {
                continue;
            }
            let mut stack = vec![p];
            seen.insert(p);
            let mut size = 0;
            while let Some(q) = stack.pop() {
                size += 1;
                for cols in &pr.sym {
                    let r = canon_plane(trl(cols, q.0, n), trl(cols, q.1, n));
                    if seen.insert(r) {
                        stack.push(r);
                    }
                }
            }
            reps.push((p, size));
        }
    }
    assert_eq!(reps.iter().map(|r| r.1).sum::<usize>(), total);
    reps
}
pub fn orbit_member(pr: &Problem, p: (u16, u16)) -> (u16, u16) {
    let n = pr.n;
    let mut seen: HashSet<(u16, u16)> = HashSet::new();
    let mut stack = vec![p];
    seen.insert(p);
    let mut last = p;
    while let Some(q) = stack.pop() {
        last = q;
        for cols in &pr.sym {
            let r = canon_plane(trl(cols, q.0, n), trl(cols, q.1, n));
            if seen.insert(r) {
                stack.push(r);
            }
        }
    }
    last
}

// ---------------------------------------------------------------- compressed vectors
// All vectors handled inside reducer_classes / helper_successors lie in a known subspace
// (the span of the pairwise products reduced modulo S+T, resp. modulo S, plus T).  For a fully
// reduced echelon basis of that span, w -> (bits of w at the pivots) is linear and injective on
// the span, so kernels, the S+T test and the deduplication by residue are unchanged when done on
// these coordinates (at most 256 of them) instead of on the 2^n-bit truth tables.  --no-compress
// switches this off; the state counts are the same (checked on mm123, README_formats.md).
pub trait Bv: Copy + Eq + std::hash::Hash + Ord {
    fn zero() -> Self;
    fn xa(&mut self, o: &Self);
    fn isz(&self) -> bool;
    fn tb(&self, p: usize) -> bool;
    fn lo(&self) -> usize;
}
impl<const N: usize> Bv for [u64; N] {
    #[inline]
    fn zero() -> Self {
        [0; N]
    }
    #[inline]
    fn xa(&mut self, o: &Self) {
        for i in 0..N {
            self[i] ^= o[i];
        }
    }
    #[inline]
    fn isz(&self) -> bool {
        self.iter().all(|&x| x == 0)
    }
    #[inline]
    fn tb(&self, p: usize) -> bool {
        (self[p >> 6] >> (p & 63)) & 1 == 1
    }
    #[inline]
    fn lo(&self) -> usize {
        for i in 0..N {
            if self[i] != 0 {
                return i * 64 + self[i].trailing_zeros() as usize;
            }
        }
        64 * N
    }
}
pub type Cv = [u64; 4];
fn proj(w: &V, pivs: &[usize]) -> Cv {
    let mut c = [0u64; 4];
    for (i, &p) in pivs.iter().enumerate() {
        if bit(w, p) {
            c[i >> 6] |= 1 << (i & 63);
        }
    }
    c
}

fn reducer_core<T: Bv>(p: &[Vec<(T, u64)>], m: usize, rem: usize) -> Vec<(u64, u64, u64)> {
    let full = (1u64 << rem) - 1;
    let mut reached: Vec<Option<(u64, u64)>> = vec![None; 1 << rem];
    let mut cnt = 0u64;
    let mut rows: Vec<(T, u64)> = vec![(T::zero(), 0); m];
    let mut u = 0u64;
    let mut lv = vec![T::zero(); m];
    let mut lp = vec![0usize; m];
    let mut lt = vec![0u64; m];
    let mut lm = vec![0u64; m];
    for s in 1u64..(1u64 << m) {
        let j = s.trailing_zeros() as usize;
        u ^= 1 << j;
        for i in 0..m {
            rows[i].0.xa(&p[j][i].0);
            rows[i].1 ^= p[j][i].1;
        }
        let mut c = 0usize;
        let mut kt: Vec<(u64, u64)> = vec![];
        for i in 0..m {
            let (mut w, mut t) = rows[i];
            let mut mask = 1u64 << i;
            for l in 0..c {
                if w.tb(lp[l]) {
                    w.xa(&lv[l]);
                    t ^= lt[l];
                    mask ^= lm[l];
                }
            }
            if w.isz() {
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
                lp[c] = w.lo();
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
            if cnt == full {
                break;
            }
        }
    }
    (1..=full).filter_map(|t| reached[t as usize].map(|(a, b)| (t, a, b))).collect()
}

fn helper_core<T: Bv>(q: &[Vec<T>], m: usize, in_st: &dyn Fn(&T) -> bool) -> Vec<(u64, u64)> {
    let mut found: HashMap<T, (u64, u64)> = HashMap::new();
    let mut ru: Vec<T> = vec![T::zero(); m];
    let mut rv: Vec<T> = vec![T::zero(); 1 << m];
    let mut u = 0u64;
    for s in 1u64..(1u64 << m) {
        let j = s.trailing_zeros() as usize;
        u ^= 1 << j;
        for i in 0..m {
            ru[i].xa(&q[j][i]);
        }
        for v in 1usize..(1usize << m) {
            let lb = v.trailing_zeros() as usize;
            let mut x = rv[v & (v - 1)];
            x.xa(&ru[lb]);
            rv[v] = x;
        }
        for v in (u as usize + 1)..(1usize << m) {
            if (u as usize ^ v) <= v {
                continue;
            }
            let r = rv[v];
            if r.isz() {
                continue;
            }
            if found.contains_key(&r) {
                continue;
            }
            if in_st(&r) {
                continue;
            }
            found.insert(r, (u << 1, (v as u64) << 1));
        }
    }
    let mut out: Vec<(T, (u64, u64))> = found.into_iter().collect();
    out.sort();
    out.into_iter().map(|x| x.1).collect()
}

pub static NO_COMPRESS: AtomicBool = AtomicBool::new(false);

pub struct Stats {
    pub states: u64,
    pub helpers: u64,
}

pub struct Ctx<'a> {
    pub pr: &'a Problem,
    pub k: usize,
    pub ea: Ech,
    pub memo: HashSet<Vec<V>>,
    pub st: Stats,
    pub stop: &'a AtomicBool,
}

impl<'a> Ctx<'a> {
    fn canon(&self, gens: &[V]) -> Vec<V> {
        let mut e = Ech::new();
        for g in &gens[self.pr.n + 1..] {
            let (r, _) = self.ea.reduce(*g, 0);
            e.insert(r, 0);
        }
        let mut idx: Vec<usize> = (0..e.dim()).collect();
        idx.sort_by_key(|&i| e.piv[i]);
        idx.iter().map(|&i| e.v[i]).collect()
    }

    fn reducer_classes(&self, gens: &[V], est: &Ech, rem: usize) -> Vec<(u64, u64, u64)> {
        let m = gens.len() - 1;
        assert!(m <= 40);
        let mut p: Vec<Vec<(V, u64)>> = vec![vec![(Z, 0); m]; m];
        for j in 0..m {
            for i in 0..m {
                p[j][i] = est.reduce(vand(&gens[1 + j], &gens[1 + i]), 0);
            }
        }
        if !NO_COMPRESS.load(Ordering::Relaxed) {
            let mut sp = Ech::new();
            for row in &p {
                for (w, _) in row {
                    sp.insert(*w, 0);
                }
            }
            if sp.dim() <= 256 {
                let pc: Vec<Vec<(Cv, u64)>> =
                    p.iter().map(|row| row.iter().map(|(w, t)| (proj(w, &sp.piv), *t)).collect()).collect();
                return reducer_core(&pc, m, rem);
            }
        }
        reducer_core(&p, m, rem)
    }

    fn helper_successors(&self, gens: &[V], es: &Ech, est: &Ech) -> Vec<(u64, u64)> {
        let m = gens.len() - 1;
        assert!(m <= 22, "helper enumeration too large");
        let mut q: Vec<Vec<V>> = vec![vec![Z; m]; m];
        for j in 0..m {
            for i in 0..m {
                q[j][i] = es.reduce(vand(&gens[1 + j], &gens[1 + i]), 0).0;
            }
        }
        if !NO_COMPRESS.load(Ordering::Relaxed) {
            // span of the residues modulo S of the targets and of all pairwise products
            let tres: Vec<V> = self.pr.targets.iter().map(|t| es.reduce(*t, 0).0).collect();
            let mut sp = Ech::new();
            for t in &tres {
                sp.insert(*t, 0);
            }
            for row in &q {
                for w in row {
                    sp.insert(*w, 0);
                }
            }
            if sp.dim() <= 256 {
                let qc: Vec<Vec<Cv>> = q.iter().map(|row| row.iter().map(|w| proj(w, &sp.piv)).collect()).collect();
                // r in S+T  <=>  (residue of r mod S) in span(residues of T): test on coordinates
                let mut tb: Vec<(Cv, usize)> = vec![];
                for t in &tres {
                    let mut c = proj(t, &sp.piv);
                    for (b, pb) in &tb {
                        if c.tb(*pb) {
                            c.xa(b);
                        }
                    }
                    if !c.isz() {
                        let pc = c.lo();
                        for (b, _) in tb.iter_mut() {
                            if b.tb(pc) {
                                b.xa(&c);
                            }
                        }
                        tb.push((c, pc));
                    }
                }
                let in_st = |r: &Cv| {
                    let mut c = *r;
                    for (b, pb) in &tb {
                        if c.tb(*pb) {
                            c.xa(b);
                        }
                    }
                    c.isz()
                };
                return helper_core(&qc, m, &in_st);
            }
        }
        let in_st = |r: &V| iz(&est.reduce(*r, 0).0);
        helper_core(&q, m, &in_st)
    }

    fn comb(gens: &[V], mask: u64) -> V {
        let mut r = Z;
        for (i, g) in gens.iter().enumerate() {
            if (mask >> i) & 1 == 1 {
                vxa(&mut r, g);
            }
        }
        r
    }

    fn dfs(&mut self, gens: &mut Vec<V>, gates: &mut Vec<(u64, u64)>) -> bool {
        if self.stop.load(Ordering::Relaxed) {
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
        for t in &self.pr.targets {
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
        self.st.states += 1;
        for (_t, um, vm) in self.reducer_classes(gens, &est, rem) {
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
            let hs = self.helper_successors(gens, &es, &est);
            self.st.helpers += hs.len() as u64;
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
        if self.memo.len() > 2_000_000 {
            self.memo.clear(); // memo is only a cache of failed states; clearing is sound
        }
        self.memo.insert(key);
        false
    }
}

fn write_circuit(pr: &Problem, gens: &[V], gates: &[(u64, u64)], path: &str) {
    let mut es = Ech::new();
    for (i, g) in gens.iter().enumerate() {
        es.insert(*g, 1 << i);
    }
    let lst = |m: u64| -> String {
        (0..64).filter(|i| (m >> i) & 1 == 1).map(|i| i.to_string()).collect::<Vec<_>>().join(" ")
    };
    let mut s = String::new();
    s += &format!("# problem {} n={} ands={}\n", pr.name, pr.n, gates.len());
    s += "# generator indices: 0 = constant 1, 1..n = inputs x0..x(n-1), n+1+i = gate i\n";
    for (u, v) in gates {
        s += &format!("G {} | {}\n", lst(*u), lst(*v));
    }
    for (t, nm) in pr.targets.iter().zip(&pr.tnames) {
        let (r, m) = es.reduce(*t, 0);
        assert!(iz(&r));
        s += &format!("O {} {}\n", nm, lst(m));
    }
    std::fs::write(path, &s).unwrap();
    print!("{}", s);
}

pub fn run(pr: Problem, args: &[String]) {
    let k: usize = args[2].parse().unwrap();
    assert!((1usize << pr.n) <= NB && (pr.n <= 6 || (1usize << pr.n) == NB));
    let mut orbits = !pr.sym.is_empty();
    let mut threads = 4usize;
    let mut range: Option<(usize, usize)> = None;
    let mut out = format!("circuit_{}_{}.txt", pr.name, k);
    let mut prefix: Vec<(u16, u16)> = vec![];
    let mut member = false;
    let mut orbits_only = false;
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--no-orbits" => orbits = false,
            "--member" => member = true,
            "--orbits-only" => orbits_only = true,
            "--no-compress" => NO_COMPRESS.store(true, Ordering::Relaxed),
            "--threads" => {
                threads = args[i + 1].parse().unwrap();
                i += 1
            }
            "--roots" => {
                let v: Vec<usize> = args[i + 1].split(':').map(|x| x.parse().unwrap()).collect();
                range = Some((v[0], v[1]));
                i += 1
            }
            "--prefix" => {
                for g in args[i + 1].split(';') {
                    let v: Vec<u16> = g.split(',').map(|x| x.parse().unwrap()).collect();
                    prefix.push((v[0], v[1]));
                }
                i += 1
            }
            "--out" => {
                out = args[i + 1].clone();
                i += 1
            }
            a => panic!("bad arg {a}"),
        }
        i += 1;
    }
    let n = pr.n;
    {
        let mut e = Ech::new();
        for g in affine_basis(n) {
            e.insert(g, 0);
        }
        for t in &pr.targets {
            assert!(e.insert(*t, 0), "targets dependent mod affine");
        }
    }
    let roots: Vec<((u16, u16), usize)> = if !prefix.is_empty() {
        orbits = false;
        vec![(prefix[0], 1)]
    } else if orbits {
        check_symmetry(&pr);
        let r = plane_orbits(&pr);
        println!("# symmetry check passed; {} plane orbits, sizes {:?}", r.len(), {
            let mut s: Vec<usize> = r.iter().map(|x| x.1).collect();
            s.sort();
            s
        });
        if orbits_only {
            for (idx, ((a, b), sz)) in r.iter().enumerate() {
                println!("orbit {} plane ({},{}) size {}", idx, a, b, sz);
            }
            return;
        }
        if member {
            r.iter().map(|&(p, sz)| (orbit_member(&pr, p), sz)).collect()
        } else {
            r
        }
    } else {
        let lim = 1u32 << n;
        let mut all = vec![];
        for a in 1..lim {
            for b in (a + 1)..lim {
                if (a ^ b) > b {
                    all.push(((a as u16, b as u16), 1));
                }
            }
        }
        all
    };
    let (lo, hi) = range.unwrap_or((0, roots.len()));
    let hi = hi.min(roots.len());
    println!("# problem {} n={} k={} orbits={} roots {}..{} of {} (mcwide, W={})", pr.name, n, k, orbits, lo, hi, roots.len(), W);
    let next = AtomicUsize::new(lo);
    let stop = AtomicBool::new(false);
    let results: Mutex<Vec<(usize, bool, u64, u64, f64)>> = Mutex::new(vec![]);
    let t0 = Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut ea = Ech::new();
                for g in affine_basis(n) {
                    ea.insert(g, 0);
                }
                let mut ctx = Ctx { pr: &pr, k, ea, memo: HashSet::new(), st: Stats { states: 0, helpers: 0 }, stop: &stop };
                loop {
                    let r = next.fetch_add(1, Ordering::SeqCst);
                    if r >= hi || stop.load(Ordering::Relaxed) {
                        break;
                    }
                    let ((a, b), _) = roots[r];
                    let mut gens = affine_basis(n);
                    let aff = affine_basis(n);
                    let lf = |l: u16| {
                        let mut v = Z;
                        for kk in 0..n {
                            if (l >> kk) & 1 == 1 {
                                vxa(&mut v, &aff[1 + kk]);
                            }
                        }
                        v
                    };
                    gens.push(vand(&lf(a), &lf(b)));
                    let mut gates = vec![((a as u64) << 1, (b as u64) << 1)];
                    for &(a2, b2) in prefix.iter().skip(1) {
                        gens.push(vand(&lf(a2), &lf(b2)));
                        gates.push(((a2 as u64) << 1, (b2 as u64) << 1));
                    }
                    ctx.memo.clear();
                    let s0 = ctx.st.states;
                    let h0 = ctx.st.helpers;
                    let t1 = Instant::now();
                    let f = ctx.dfs(&mut gens, &mut gates);
                    let dt = t1.elapsed().as_secs_f64();
                    if f {
                        stop.store(true, Ordering::SeqCst);
                        println!("FOUND circuit with {} ANDs (root {})", gates.len(), r);
                        write_circuit(&pr, &gens, &gates, &out);
                    }
                    let line = format!(
                        "root {} plane ({},{}) {} states {} helpers {} time {:.2}s",
                        r,
                        a,
                        b,
                        if f { "FOUND" } else { "none" },
                        ctx.st.states - s0,
                        ctx.st.helpers - h0,
                        dt
                    );
                    println!("{}", line);
                    std::io::stdout().flush().unwrap();
                    results.lock().unwrap().push((r, f, ctx.st.states - s0, ctx.st.helpers - h0, dt));
                }
            });
        }
    });
    let res = results.into_inner().unwrap();
    let found = res.iter().any(|r| r.1);
    let done = res.len();
    println!(
        "# SUMMARY problem {} k={} roots done {}/{} found={} states={} wall={:.1}s",
        pr.name,
        k,
        done,
        hi - lo,
        found,
        res.iter().map(|r| r.2).sum::<u64>(),
        t0.elapsed().as_secs_f64()
    );
    if !found && done == hi - lo {
        println!("# RESULT: no circuit with <= {} AND gates for roots {}..{}", k, lo, hi);
    }
}
