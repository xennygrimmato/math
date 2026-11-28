// Problems of the width-generic search (include!d into core.rs).
//
// <p,m,q>: A is p x m, B is m x q, inputs row-major: a(i,k) = x[i*m+k], b(k,j) = x[p*m+k*q+j].
// Targets c_ij = sum_k a_ik b_kj, in the order (i,j) row-major; names c{i+1}{j+1}, or c{j+1} if p = 1.
// Symmetry generators (README_formats.md): (A,B) -> (P A Q^-1, Q B R^-1) with P, Q, R running over
// generators of GL_p, GL_m, GL_q (adjacent transpositions and I + E_01), plus (A,B) -> (B^T, A^T)
// when p = m = q.  Names ending in "x" (only p = 1) add the Boolean substitutions
// b_00 -> b_00 + a_0 and (m >= 2) b_00 -> b_00 + a_1, b_10 -> b_10 + a_0, which add a_0 a_0 = a_0,
// resp. a_0 a_1 + a_1 a_0 = 0, to c_1: they preserve A+T because x*x = x.

type Mat = Vec<Vec<u8>>;

fn mmul(a: &Mat, b: &Mat) -> Mat {
    let (r, s, c) = (a.len(), b.len(), b[0].len());
    let mut o = vec![vec![0u8; c]; r];
    for i in 0..r {
        for j in 0..c {
            for k in 0..s {
                o[i][j] ^= a[i][k] & b[k][j];
            }
        }
    }
    o
}
fn ident(d: usize) -> Mat {
    (0..d).map(|i| (0..d).map(|j| (i == j) as u8).collect()).collect()
}
fn minv(a: &Mat) -> Mat {
    // inverse over F2 by brute force over the (small) matrix group: Gauss-Jordan
    let d = a.len();
    let mut m: Vec<Vec<u8>> = a.iter().zip(ident(d)).map(|(r, e)| r.iter().cloned().chain(e).collect()).collect();
    for c in 0..d {
        let p = (c..d).find(|&r| m[r][c] == 1).expect("singular");
        m.swap(c, p);
        for r in 0..d {
            if r != c && m[r][c] == 1 {
                let row = m[c].clone();
                for (x, y) in m[r].iter_mut().zip(row) {
                    *x ^= y;
                }
            }
        }
    }
    let inv: Mat = m.iter().map(|r| r[d..].to_vec()).collect();
    assert_eq!(mmul(a, &inv), ident(d));
    inv
}
fn gl_gens(d: usize) -> Vec<Mat> {
    let mut g = vec![];
    for i in 0..d.saturating_sub(1) {
        let mut s = ident(d);
        s.swap(i, i + 1);
        g.push(s);
    }
    if d >= 2 {
        let mut t = ident(d);
        t[0][1] = 1;
        g.push(t);
    }
    g
}

fn mm_problem(name: &str, p: usize, m: usize, q: usize, boolean_extra: bool) -> Problem {
    let n = p * m + m * q;
    let ai = move |i: usize, k: usize| i * m + k;
    let bi = move |k: usize, j: usize| p * m + k * q + j;
    let mut targets = vec![];
    let mut tnames = vec![];
    for i in 0..p {
        for j in 0..q {
            let terms: Vec<_> = (0..m).map(|k| (ai(i, k), bi(k, j))).collect();
            targets.push(quad(n, &terms));
            tnames.push(if p > 1 { format!("c{}{}", i + 1, j + 1) } else { format!("c{}", j + 1) });
        }
    }
    let split = |x: u16| -> (Mat, Mat) {
        let a = (0..p).map(|i| (0..m).map(|k| ((x >> ai(i, k)) & 1) as u8).collect()).collect();
        let b = (0..m).map(|k| (0..q).map(|j| ((x >> bi(k, j)) & 1) as u8).collect()).collect();
        (a, b)
    };
    let join = |a: &Mat, b: &Mat| -> u16 {
        let mut x = 0u16;
        for i in 0..p {
            for k in 0..m {
                x |= (a[i][k] as u16) << ai(i, k);
            }
        }
        for k in 0..m {
            for j in 0..q {
                x |= (b[k][j] as u16) << bi(k, j);
            }
        }
        x
    };
    let mut sym: Vec<Vec<u16>> = vec![];
    let mut triples: Vec<(Mat, Mat, Mat)> = vec![];
    for g in gl_gens(p) {
        triples.push((g, ident(m), ident(q)));
    }
    for g in gl_gens(m) {
        triples.push((ident(p), g, ident(q)));
    }
    for g in gl_gens(q) {
        triples.push((ident(p), ident(m), g));
    }
    for (pp, qq, rr) in &triples {
        let qi = minv(qq);
        let ri = minv(rr);
        sym.push(
            (0..n)
                .map(|k| {
                    let (a, b) = split(1u16 << k);
                    join(&mmul(&mmul(pp, &a), &qi), &mmul(&mmul(qq, &b), &ri))
                })
                .collect(),
        );
    }
    if p == m && m == q {
        let tr = |x: &Mat| -> Mat { (0..x[0].len()).map(|j| (0..x.len()).map(|i| x[i][j]).collect()).collect() };
        sym.push(
            (0..n)
                .map(|k| {
                    let (a, b) = split(1u16 << k);
                    join(&tr(&b), &tr(&a))
                })
                .collect(),
        );
    }
    if boolean_extra {
        assert_eq!(p, 1);
        let g1 = |x: u16| x ^ (((x >> ai(0, 0)) & 1) << bi(0, 0));
        sym.push((0..n).map(|k| g1(1u16 << k)).collect());
        if m >= 2 {
            let g2 = |x: u16| x ^ (((x >> ai(0, 1)) & 1) << bi(0, 0)) ^ (((x >> ai(0, 0)) & 1) << bi(1, 0));
            sym.push((0..n).map(|k| g2(1u16 << k)).collect());
        }
    }
    Problem { name: name.into(), n, targets, tnames, sym }
}

pub fn problem(name: &str) -> Problem {
    match name {
        "mm222" => mm_problem(name, 2, 2, 2, false),
        "mm123" => mm_problem(name, 1, 2, 3, false),
        "mm123x" => mm_problem(name, 1, 2, 3, true),
        "mm221" => mm_problem(name, 2, 2, 1, false),
        "mm223" => mm_problem(name, 2, 2, 3, false),
        "mm124" => mm_problem(name, 1, 2, 4, false),
        "mm124x" => mm_problem(name, 1, 2, 4, true),
        "mm133" => mm_problem(name, 1, 3, 3, false),
        "mm133x" => mm_problem(name, 1, 3, 3, true),
        _ => panic!("unknown problem {name}"),
    }
}

pub fn problem_n(name: &str) -> usize {
    problem_dims(name).map(|(p, m, q)| p * m + m * q).expect("unknown problem")
}
pub fn problem_dims(name: &str) -> Option<(usize, usize, usize)> {
    Some(match name.trim_end_matches('x') {
        "mm222" => (2, 2, 2),
        "mm123" => (1, 2, 3),
        "mm221" => (2, 2, 1),
        "mm223" => (2, 2, 3),
        "mm124" => (1, 2, 4),
        "mm133" => (1, 3, 3),
        _ => return None,
    })
}
