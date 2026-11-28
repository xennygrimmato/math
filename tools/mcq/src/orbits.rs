//! Orbits of m-dimensional spaces of alternating forms on F2^n under GL_n(F2), by exhaustive
//! traversal: every m-subspace of F2^np is visited once.

use crate::forms::*;
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub struct Fx(u64);
impl Hasher for Fx {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 29)
    }
    fn write(&mut self, b: &[u8]) {
        for &x in b {
            self.0 = (self.0.rotate_left(5) ^ x as u64).wrapping_mul(0x517cc1b727220a95);
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517cc1b727220a95);
    }
}
pub type FxSet = HashSet<u64, BuildHasherDefault<Fx>>;

/// The substitution x -> M x (M given by rows as bit masks) acts on forms by
/// x_i x_j -> (M_i . x)(M_j . x).  Returns the full table mask -> mask.
pub fn action_table(n: usize, rows: &[u32]) -> Vec<u16> {
    let pairs = pair_list(n);
    let np = pairs.len();
    let mut img = vec![0u16; np];
    for (p, &(i, j)) in pairs.iter().enumerate() {
        let mut m = 0u16;
        for (q, &(a, b)) in pairs.iter().enumerate() {
            let v = ((rows[i] >> a) & (rows[j] >> b) & 1) ^ ((rows[i] >> b) & (rows[j] >> a) & 1);
            if v == 1 {
                m |= 1 << q;
            }
        }
        img[p] = m;
    }
    let mut tab = vec![0u16; 1 << np];
    for m in 1..(1usize << np) {
        let p = m.trailing_zeros() as usize;
        tab[m] = tab[m & (m - 1)] ^ img[p];
    }
    tab
}

/// Two generators of GL_n(F2): the transvection x_0 -> x_0 + x_1 and the cyclic shift.
pub fn gl_generators(n: usize) -> Vec<Vec<u32>> {
    let mut t: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
    t[0] |= 2;
    let c: Vec<u32> = (0..n).map(|i| 1u32 << ((i + 1) % n)).collect();
    vec![t, c]
}

#[inline]
pub fn pack(np: usize, b: &[u16]) -> u64 {
    let mut k = 0u64;
    for (i, &x) in b.iter().enumerate() {
        k |= (x as u64) << (np * i);
    }
    k
}
#[inline]
pub fn unpack(np: usize, m: usize, k: u64) -> Vec<u16> {
    (0..m).map(|i| ((k >> (np * i)) & ((1 << np) - 1)) as u16).collect()
}

pub fn gauss_binom(nn: usize, m: usize) -> u128 {
    let mut num = 1u128;
    let mut den = 1u128;
    for i in 0..m {
        num *= (1u128 << (nn - i)) - 1;
        den *= (1u128 << (i + 1)) - 1;
    }
    num / den
}

/// Calls f(key) for every m-dimensional subspace of F2^np (key = packed canonical basis).
pub fn for_all_subspaces(np: usize, m: usize, f: &mut dyn FnMut(u64)) {
    // pivots p_1 > p_2 > ... > p_m
    fn rows(np: usize, piv: &[usize], i: usize, key: u64, f: &mut dyn FnMut(u64)) {
        if i == piv.len() {
            f(key);
            return;
        }
        let p = piv[i];
        let mut free: u16 = ((1u32 << p) - 1) as u16;
        for &q in &piv[i + 1..] {
            free &= !(1 << q);
        }
        let mut s = free;
        loop {
            let row = (1u16 << p) | s;
            rows(np, piv, i + 1, key | ((row as u64) << (np * i)), f);
            if s == 0 {
                break;
            }
            s = (s - 1) & free;
        }
    }
    fn pivs(np: usize, m: usize, piv: &mut Vec<usize>, f: &mut dyn FnMut(u64)) {
        if piv.len() == m {
            rows(np, piv, 0, 0, f);
            return;
        }
        let hi = if let Some(&l) = piv.last() { l } else { np };
        let need = m - piv.len();
        for p in (need - 1..hi).rev() {
            piv.push(p);
            pivs(np, m, piv, f);
            piv.pop();
        }
    }
    if m == 0 {
        f(0);
        return;
    }
    pivs(np, m, &mut vec![], f);
}

pub enum Visited {
    Bits(Vec<u64>),
    Set(FxSet),
}
impl Visited {
    pub fn new(bits: usize) -> Visited {
        if bits <= 32 {
            Visited::Bits(vec![0u64; 1usize << bits.saturating_sub(6).max(0)])
        } else {
            Visited::Set(FxSet::default())
        }
    }
    /// returns true if newly inserted
    #[inline]
    pub fn insert(&mut self, k: u64) -> bool {
        match self {
            Visited::Bits(v) => {
                let w = (k >> 6) as usize;
                let b = 1u64 << (k & 63);
                if v[w] & b != 0 {
                    false
                } else {
                    v[w] |= b;
                    true
                }
            }
            Visited::Set(s) => s.insert(k),
        }
    }
    #[inline]
    pub fn contains(&self, k: u64) -> bool {
        match self {
            Visited::Bits(v) => v[(k >> 6) as usize] & (1u64 << (k & 63)) != 0,
            Visited::Set(s) => s.contains(&k),
        }
    }
}

/// Orbit representatives (first subspace of each orbit in the enumeration order) and orbit sizes.
/// If `label` is given (a byte per packed key, np*m <= 32), every subspace gets its orbit index.
pub fn orbits(n: usize, m: usize, label: Option<&mut Vec<u8>>) -> Vec<(Vec<u16>, u64)> {
    let np = n * (n - 1) / 2;
    let gens: Vec<Vec<u16>> = gl_generators(n).iter().map(|g| action_table(n, g)).collect();
    orbits_gen(np, m, &gens, label)
}

/// Bilinear maps F2^a x F2^b -> F2^m as m-dimensional spaces of a x b matrices (bit i*b+j = entry
/// (i,j)): generators of GL_a x GL_b (and the transposition if a = b) as tables on F2^(ab).
pub fn bilinear_generators(a: usize, b: usize) -> Vec<Vec<u16>> {
    let np = a * b;
    let mut perms: Vec<Box<dyn Fn(usize, usize) -> Vec<(usize, usize)>>> = vec![];
    // row transvection: row 0 += row 1 (entry (1,j) also contributes to (0,j)); row shift
    if a >= 2 {
        perms.push(Box::new(|i, j| if i == 1 { vec![(1, j), (0, j)] } else { vec![(i, j)] }));
        perms.push(Box::new(move |i, j| vec![((i + 1) % a, j)]));
    }
    if b >= 2 {
        perms.push(Box::new(|i, j| if j == 1 { vec![(i, 1), (i, 0)] } else { vec![(i, j)] }));
        perms.push(Box::new(move |i, j| vec![(i, (j + 1) % b)]));
    }
    if a == b {
        perms.push(Box::new(|i, j| vec![(j, i)]));
    }
    perms
        .iter()
        .map(|f| {
            let mut img = vec![0u16; np];
            for i in 0..a {
                for j in 0..b {
                    for (i2, j2) in f(i, j) {
                        img[i * b + j] ^= 1 << (i2 * b + j2);
                    }
                }
            }
            let mut tab = vec![0u16; 1 << np];
            for x in 1..(1usize << np) {
                tab[x] = tab[x & (x - 1)] ^ img[x.trailing_zeros() as usize];
            }
            tab
        })
        .collect()
}

pub fn orbits_gen(np: usize, m: usize, gens: &[Vec<u16>], mut label: Option<&mut Vec<u8>>) -> Vec<(Vec<u16>, u64)> {
    assert!(np * m <= 64);
    let mut vis = Visited::new(np * m);
    let mut reps: Vec<(Vec<u16>, u64)> = vec![];
    let mut stack: Vec<u64> = vec![];
    let mut total = 0u128;
    for_all_subspaces(np, m, &mut |key| {
        if vis.contains(key) {
            return;
        }
        let idx = reps.len();
        vis.insert(key);
        stack.push(key);
        let mut size = 0u64;
        let mut tmp = vec![0u16; m];
        while let Some(k) = stack.pop() {
            size += 1;
            if let Some(l) = label.as_deref_mut() {
                l[k as usize] = idx as u8;
            }
            for g in gens {
                for i in 0..m {
                    tmp[i] = g[((k >> (np * i)) & ((1 << np) - 1)) as usize];
                }
                let b = rref(&tmp);
                debug_assert_eq!(b.len(), m);
                let k2 = pack(np, &b);
                if vis.insert(k2) {
                    stack.push(k2);
                }
            }
        }
        total += size as u128;
        reps.push((unpack(np, m, key), size));
    });
    assert_eq!(total, gauss_binom(np, m), "orbit sizes do not add up to the number of subspaces");
    reps
}
