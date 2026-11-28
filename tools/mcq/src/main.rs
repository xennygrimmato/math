//! mcq: does degree > 2 help when computing several quadratic forms over F2?
//! See README.md in this folder and research/mm/quadratic-question.md.
//!
//! Subcommands
//!   orbits <n> <m>                      orbit representatives of m-spaces of forms under GL_n
//!   scan <n> <m> [--threads t] [--allroots] [--limit s]
//!                                       for every orbit: MC_q, the restriction lower bound, and
//!                                       (where the bound is not tight) an exact circuit search
//!   scan6 [--threads t] [--limit s]     the same for n = 6, m = 3 on a covering set of spaces
//!   mcq <n> <hex,hex,..>                MC_q of one space, with a witness
//!   search <n> <k> "<t1>;<t2>;.." [--viable] [--threads t] [--out file] [--name s]
//!                                       exact circuit search for arbitrary targets (ANF strings)
//!   reps6 <d>                           n = 6: covering set of d-spaces (d = 3, 4), see src/stab.rs
//!   scanfile <n> <file>                 like scan, for the spaces listed in a file
//!   lemmaq [n]                          exhaustive check of Lemma Q in n <= 6 variables

mod forms;
mod orbits;
mod search;
mod stab;

use forms::*;
use search::*;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

fn form_tt<const W: usize>(n: usize, f: u16) -> V<W> {
    let pairs = pair_list(n);
    let monos: Vec<Vec<usize>> = pairs.iter().enumerate().filter(|(p, _)| (f >> p) & 1 == 1).map(|(_, &(i, j))| vec![i, j]).collect();
    poly(n, &monos)
}

fn parse_poly(s: &str) -> Vec<Vec<usize>> {
    let mut monos = vec![];
    for term in s.split('+') {
        let term = term.trim();
        if term == "1" {
            monos.push(vec![]);
            continue;
        }
        let mut m = vec![];
        for f in term.split('x').skip(1) {
            m.push(f.parse::<usize>().expect("bad monomial"));
        }
        assert!(!m.is_empty(), "bad term {term}");
        monos.push(m);
    }
    monos
}

fn arg_val(args: &[String], key: &str) -> Option<String> {
    args.iter().position(|a| a == key).map(|i| args[i + 1].clone())
}

struct Row {
    idx: usize,
    rep: Vec<u16>,
    size: u64,
    q: u8,
    lb: u8,
    nviable: usize,
    result: String,
    states: u64,
    secs: f64,
}

/// MC_q, lower bound and (if needed) circuit search for one space.
fn process(sol: &mut Solver, n: usize, idx: usize, rep: &[u16], size: u64, allroots: bool, limit: u64, circ_dir: &Option<String>, greedy: bool) -> Row {
    let t0 = Instant::now();
    let q = sol.mcq(n, rep);
    let (lb, r) = sol.lb(n, rep);
    let mut row = Row { idx, rep: rep.to_vec(), size, q, lb, nviable: 0, result: "LB".into(), states: 0, secs: 0.0 };
    assert!(lb <= q, "lower bound exceeds MC_q: bug");
    if lb < q || allroots {
        // is there a circuit with q-1 gates?
        let k = (q - 1) as usize;
        let roots = if allroots { all_planes(n) } else { viable_planes(n, &r, q - 2) };
        row.nviable = roots.len();
        let targets: Vec<V<1>> = rep.iter().map(|&f| form_tt::<1>(n, f)).collect();
        if k < rep.len() {
            row.result = "DIM".into();
        } else {
            let mut ctx = Ctx::<1>::new(n, targets.clone(), k);
            ctx.limit = limit;
            ctx.greedy = greedy;
            ctx.finder = std::env::args().any(|a| a == "--finder");
            match ctx.run(&roots) {
                Some((gens, gates)) => {
                    row.result = "COUNTEREXAMPLE".into();
                    let specs: Vec<String> = rep.iter().map(|&f| fmt_form(n, f)).collect();
                    let txt = circuit_text(&format!("space_n{}_{}", n, fmt_space(rep)), n, &targets, &specs, &gens, &gates);
                    if let Some(d) = circ_dir {
                        std::fs::create_dir_all(d).unwrap();
                        std::fs::write(format!("{}/cex_n{}_{}.txt", d, n, fmt_space(rep).replace(',', "_")), &txt).unwrap();
                    }
                    eprintln!("!!! COUNTEREXAMPLE n={} space {} MC_q={} circuit with {} gates:\n{}", n, fmt_space(rep), q, k, txt);
                }
                None => {
                    row.result = if ctx.aborted { "ABORTED".into() } else if ctx.finder { "NOTFOUND".into() } else { "SEARCH".into() };
                }
            }
            row.states = ctx.states;
        }
    }
    row.secs = t0.elapsed().as_secs_f64();
    row
}

fn row_line(n: usize, r: &Row) -> String {
    format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.2}", n, r.rep.len(), r.idx, fmt_space(&r.rep), r.size, r.q, r.lb, r.nviable, r.result, r.states, r.secs)
}

/// Rows are appended to the journal file (if given) as they finish; rows already in the journal
/// (same index and space, not ABORTED) are not recomputed, so an interrupted run can be resumed.
fn run_rows(n: usize, reps: &[(Vec<u16>, u64)], threads: usize, allroots: bool, limit: u64, circ_dir: Option<String>, progress: bool, journal: Option<String>) -> Vec<Row> {
    let greedy = std::env::args().any(|a| a == "--greedy");
    let next = AtomicUsize::new(0);
    let mut done: std::collections::HashMap<usize, Row> = std::collections::HashMap::new();
    if let Some(j) = &journal {
        if let Ok(txt) = std::fs::read_to_string(j) {
            for l in txt.lines() {
                let w: Vec<&str> = l.split('\t').collect();
                if w.len() == 11 && w[0].parse::<usize>() == Ok(n) && w[8] != "ABORTED" {
                    let idx: usize = w[2].parse().unwrap();
                    if idx < reps.len() && fmt_space(&reps[idx].0) == w[3] {
                        done.insert(idx, Row { idx, rep: reps[idx].0.clone(), size: w[4].parse().unwrap(), q: w[5].parse().unwrap(), lb: w[6].parse().unwrap(), nviable: w[7].parse().unwrap(), result: w[8].to_string(), states: w[9].parse().unwrap(), secs: w[10].parse().unwrap() });
                    }
                }
            }
            eprintln!("# journal {}: {} rows reused", j, done.len());
        }
    }
    let jfile: Mutex<Option<std::fs::File>> = Mutex::new(journal.as_ref().map(|j| std::fs::OpenOptions::new().create(true).append(true).open(j).unwrap()));
    let done_ref = &done;
    let rows: Mutex<Vec<Row>> = Mutex::new(vec![]);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sol = Solver::new(n);
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    if i >= reps.len() {
                        break;
                    }
                    if done_ref.contains_key(&i) {
                        continue;
                    }
                    let row = process(&mut sol, n, i, &reps[i].0, reps[i].1, allroots, limit, &circ_dir, greedy);
                    if let Some(f) = jfile.lock().unwrap().as_mut() {
                        writeln!(f, "{}", row_line(n, &row)).unwrap();
                        f.flush().unwrap();
                    }
                    if progress && (i % 1000 == 0 || row.result != "LB") {
                        eprintln!("# {}/{} space {} q={} lb={} {} states={} {:.1}s", i, reps.len(), fmt_space(&row.rep), row.q, row.lb, row.result, row.states, row.secs);
                    }
                    rows.lock().unwrap().push(row);
                }
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.extend(done.into_values());
    rows.sort_by_key(|r| r.idx);
    rows
}

fn print_rows(n: usize, m: usize, rows: &[Row]) {
    println!("n\tm\tidx\tspace\torbit_size\tMCq\tLB\troots\tresult\tstates\tsecs");
    for r in rows {
        println!("{}", row_line(n, r));
    }
    let mut hist = std::collections::BTreeMap::new();
    for r in rows {
        *hist.entry((r.q, r.lb, r.result.clone())).or_insert(0usize) += 1;
    }
    eprintln!("# SUMMARY n={} m={}: {} spaces; (MCq, LB, result) -> count: {:?}", n, m, rows.len(), hist);
    let bad = rows.iter().filter(|r| r.result == "COUNTEREXAMPLE" || r.result == "ABORTED").count();
    eprintln!("# counterexamples or aborted: {}", bad);
}

fn reps_for(n: usize, m: usize) -> Vec<(Vec<u16>, u64)> {
    let np = n * (n - 1) / 2;
    if 2 * m <= np {
        orbits::orbits(n, m, None)
    } else {
        // duality: U -> orthogonal complement is a bijection between orbits (see README)
        orbits::orbits(n, np - m, None).into_iter().map(|(u, s)| (complement(np, &u), s)).collect()
    }
}

fn cmd_scan6(threads: usize, limit: u64, circ_dir: Option<String>, list_only: bool, journal: Option<String>) {
    let n = 6;
    let np = 15;
    let t0 = Instant::now();
    let mut label = vec![255u8; 1usize << 30];
    let reps2 = orbits::orbits(n, 2, Some(&mut label));
    assert!(reps2.len() < 255);
    eprintln!("# n=6: {} orbits of 2-spaces ({:.0}s)", reps2.len(), t0.elapsed().as_secs_f64());
    // every 3-space T is GL-equivalent to U_i + <v> where i is the least orbit index among the
    // 2-subspaces of T; so it is enough to take, for each i, the spaces U_i + <v> all of whose
    // 2-subspaces have orbit index >= i.
    let mut cands: Vec<(Vec<u16>, u64)> = vec![];
    let mut seen = orbits::FxSet::default();
    for (i, (u, _)) in reps2.iter().enumerate() {
        let pivmask: u16 = u.iter().map(|y| 1u16 << (15 - y.leading_zeros())).fold(0, |a, b| a | b);
        let mut cnt = 0;
        for v in 1u16..(1 << np) {
            if v & pivmask != 0 {
                continue;
            }
            let t = rref(&[u[0], u[1], v]);
            debug_assert_eq!(t.len(), 3);
            let key = orbits::pack(np, &t);
            if seen.contains(&key) {
                continue;
            }
            let el = span_elems(&t);
            let mut ok = true;
            'outer: for a in 1..8 {
                for b in (a + 1)..8 {
                    if (a ^ b) > b {
                        let w = rref(&[el[a], el[b]]);
                        if (label[orbits::pack(np, &w) as usize] as usize) < i {
                            ok = false;
                            break 'outer;
                        }
                    }
                }
            }
            if ok {
                seen.insert(key);
                cands.push((t, i as u64));
                cnt += 1;
            }
        }
        eprintln!("# 2-space orbit {} rep {} size {}: {} candidate 3-spaces", i, fmt_space(u), reps2[i].1, cnt);
    }
    drop(label);
    eprintln!("# {} candidate 3-spaces in total ({:.0}s)", cands.len(), t0.elapsed().as_secs_f64());
    if list_only {
        for (t, i) in &cands {
            println!("{}\t{}", fmt_space(t), i);
        }
        return;
    }
    let rows = run_rows(n, &cands, threads, false, limit, circ_dir, true, journal.clone());
    print_rows(n, 3, &rows);
}

// ------------------------------------------------------------------ Lemma Q
fn mobius(mut f: u64, n: usize) -> u64 {
    for i in 0..n {
        let mut mask = 0u64;
        for p in 0..(1usize << n) {
            if (p >> i) & 1 == 0 {
                mask |= 1 << p;
            }
        }
        f ^= (f & mask) << (1 << i);
    }
    f
}
/// Lemma Q: if u, v and u*v all have degree <= 2 then u*v lies in span{1,u,v} + affine + (a form of rank <= 2).
fn cmd_lemmaq(n: usize) {
    let geo = Geo::new(n);
    let full: u64 = if n == 6 { !0 } else { (1u64 << (1 << n)) - 1 };
    let x = |k: usize| -> u64 { var::<1>(n, k)[0] };
    // basis of functions of degree <= 2
    let mut basis = vec![full];
    for k in 0..n {
        basis.push(x(k));
    }
    for &(i, j) in &geo.pairs {
        basis.push(x(i) & x(j));
    }
    let d = basis.len();
    let mut himask = 0u64; // ANF positions of degree >= 3
    for p in 0..(1u64 << n) {
        if p.count_ones() >= 3 {
            himask |= 1 << p;
        }
    }
    let qpart = |f: u64| -> u16 {
        let a = mobius(f, n);
        let mut m = 0u16;
        for (p, &(i, j)) in geo.pairs.iter().enumerate() {
            if (a >> ((1u64 << i) | (1 << j))) & 1 == 1 {
                m |= 1 << p;
            }
        }
        m
    };
    let mut us: Vec<(String, u64)> = vec![("x0".into(), x(0))];
    let mut q = 0u64;
    for h in 1..=(n / 2) {
        q ^= x(2 * h - 2) & x(2 * h - 1);
        us.push((format!("Q{}", h), q));
        if 2 * h < n {
            us.push((format!("Q{}+x{}", h, 2 * h), q ^ x(2 * h)));
        }
    }
    let mut total_fail = 0u64;
    for (name, u) in us {
        // kernel of v -> (ANF of u*v in degree >= 3) on the basis
        let mut rows: Vec<(u64, u32)> = (0..d).map(|i| (mobius(u & basis[i], n) & himask, 1u32 << i)).collect();
        let mut ker = vec![];
        let mut piv: Vec<(u64, u32)> = vec![];
        for (mut w, mut c) in rows.drain(..) {
            for &(pw, pc) in &piv {
                if (w >> pw.trailing_zeros()) & 1 == 1 {
                    w ^= pw;
                    c ^= pc;
                }
            }
            if w == 0 {
                ker.push(c);
            } else {
                piv.push((w, c));
            }
        }
        let qu = qpart(u);
        let mut fails = 0u64;
        let mut nontrivial = 0u64;
        let kd = ker.len();
        let mut v = 0u64;
        for s in 0u64..(1u64 << kd) {
            if s > 0 {
                let j = s.trailing_zeros() as usize;
                let c = ker[j];
                for i in 0..d {
                    if (c >> i) & 1 == 1 {
                        v ^= basis[i];
                    }
                }
            }
            let w = u & v;
            debug_assert_eq!(mobius(w, n) & himask, 0);
            let (qv, qw) = (qpart(v), qpart(w));
            let ok = [qw, qw ^ qu, qw ^ qv, qw ^ qu ^ qv].iter().any(|&f| geo.rank[f as usize] <= 2);
            if !ok {
                fails += 1;
            }
            if ![qw, qw ^ qu, qw ^ qv, qw ^ qu ^ qv].iter().any(|&f| f == 0) {
                nontrivial += 1;
            }
        }
        println!("n={} u={} dim V_u={} pairs checked={} with u*v outside span(1,u,v)+affine: {} failures: {}", n, name, kd, 1u64 << kd, nontrivial, fails);
        total_fail += fails;
    }
    println!("LEMMA Q n={}: {}", n, if total_fail == 0 { "holds for all pairs (u,v)" } else { "FAILS" });
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: mcq orbits|scan|scan6|mcq|search|lemmaq ... (see src/main.rs)");
        std::process::exit(2);
    }
    let threads: usize = arg_val(&args, "--threads").map(|x| x.parse().unwrap()).unwrap_or(4);
    let limit: u64 = arg_val(&args, "--limit").map(|x| x.parse().unwrap()).unwrap_or(0);
    let circ_dir = arg_val(&args, "--circuits");
    let journal = arg_val(&args, "--journal");
    match args[1].as_str() {
        "orbits" => {
            let n: usize = args[2].parse().unwrap();
            let m: usize = args[3].parse().unwrap();
            // --direct: enumerate the m-spaces themselves even if 2m > np (no duality)
            let reps = if args.iter().any(|a| a == "--direct") { orbits::orbits(n, m, None) } else { reps_for(n, m) };
            for (u, s) in &reps {
                println!("{}\t{}", fmt_space(u), s);
            }
            eprintln!("# n={} m={}: {} orbits", n, m, reps.len());
        }
        "scan" => {
            let n: usize = args[2].parse().unwrap();
            let m: usize = args[3].parse().unwrap();
            let reps = reps_for(n, m);
            eprintln!("# n={} m={}: {} orbits", n, m, reps.len());
            let rows = run_rows(n, &reps, threads, args.iter().any(|a| a == "--allroots"), limit, circ_dir, false, journal.clone());
            print_rows(n, m, &rows);
        }
        "scan6" => cmd_scan6(threads, limit, circ_dir, args.iter().any(|a| a == "--list"), journal),
        "scanfile" => {
            // scanfile <n> <file with one space per line (first column)>
            let n: usize = args[2].parse().unwrap();
            let reps: Vec<(Vec<u16>, u64)> = std::fs::read_to_string(&args[3]).unwrap().lines().filter(|l| !l.starts_with('#') && !l.is_empty()).map(|l| (rref(&parse_space(l.split('\t').next().unwrap())), 0)).collect();
            let m = reps.first().map(|r| r.0.len()).unwrap_or(0);
            let rows = run_rows(n, &reps, threads, args.iter().any(|a| a == "--allroots"), limit, circ_dir, true, journal.clone());
            print_rows(n, m, &rows);
        }
        "mcq" => {
            let n: usize = args[2].parse().unwrap();
            let t = rref(&parse_space(&args[3]));
            let mut sol = Solver::new(n);
            let m = t.len();
            let mut h = 0;
            let helpers = loop {
                if let Some(hs) = sol.try_h(n, &t, h) {
                    break hs;
                }
                h += 1;
            };
            let (lb, r) = sol.lb(n, &t);
            println!("space {} = {:?}", fmt_space(&t), t.iter().map(|&f| fmt_form(n, f)).collect::<Vec<_>>());
            println!("dim {} MC_q {} helpers {:?}", m, m + h, helpers.iter().map(|&f| fmt_form(n, f)).collect::<Vec<_>>());
            println!("restriction lower bound {} ; MC_q of the restrictions to ker L, L=1..: {:?}", lb, &r[1..]);
        }
        "search" => {
            let n: usize = args[2].parse().unwrap();
            let k: usize = args[3].parse().unwrap();
            let specs: Vec<String> = args[4].split(';').map(|s| s.trim().to_string()).collect();
            let name = arg_val(&args, "--name").unwrap_or("custom".into());
            let out = arg_val(&args, "--out");
            let roots = all_planes(n);
            let t0 = Instant::now();
            if n <= 6 {
                search_cmd::<1>(n, k, &specs, &name, &roots, threads, limit, out);
            } else {
                search_cmd::<4>(n, k, &specs, &name, &roots, threads, limit, out);
            }
            eprintln!("# wall {:.1}s", t0.elapsed().as_secs_f64());
        }
        "bilin" => {
            // bilin <a> <b> <m>: orbit representatives of m-dimensional spaces of bilinear forms
            // F2^a x F2^b -> F2 under GL_a x GL_b (and transposition if a = b), written as
            // quadratic forms in n = a + b variables (x_0..x_{a-1} and x_a..x_{a+b-1})
            let a: usize = args[2].parse().unwrap();
            let b: usize = args[3].parse().unwrap();
            let m: usize = args[4].parse().unwrap();
            let np = a * b;
            let gens = orbits::bilinear_generators(a, b);
            let reps: Vec<(Vec<u16>, u64)> = if 2 * m <= np {
                orbits::orbits_gen(np, m, &gens, None)
            } else {
                orbits::orbits_gen(np, np - m, &gens, None).into_iter().map(|(u, s)| (complement(np, &u), s)).collect()
            };
            let n = a + b;
            let pairs = pair_list(n);
            for (u, s) in &reps {
                let forms: Vec<u16> = u
                    .iter()
                    .map(|&x| {
                        let mut f = 0u16;
                        for i in 0..a {
                            for j in 0..b {
                                if (x >> (i * b + j)) & 1 == 1 {
                                    f |= 1 << pairs.iter().position(|&p| p == (i, a + j)).unwrap();
                                }
                            }
                        }
                        f
                    })
                    .collect();
                println!("{}\t{}", fmt_space(&rref(&forms)), s);
            }
            eprintln!("# bilinear {}x{} m={}: {} orbits", a, b, m, reps.len());
        }
        "reps6" => {
            // reps6 <d>: representatives (a covering set, nearly one per orbit) of d-spaces, n = 6, d = 3 or 4
            let d: usize = args[2].parse().unwrap();
            let reps = stab::reps6(d);
            for (t, i) in &reps {
                println!("{}\t{}", fmt_space(t), i);
            }
            eprintln!("# n=6 d={}: {} representatives", d, reps.len());
        }
        "lemmaq" => {
            let n: usize = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(6);
            cmd_lemmaq(n);
        }
        a => panic!("unknown subcommand {a}"),
    }
}

fn search_cmd<const W: usize>(n: usize, k: usize, specs: &[String], name: &str, roots: &[(u8, u8)], threads: usize, limit: u64, out: Option<String>) {
    let targets: Vec<V<W>> = specs.iter().map(|s| poly::<W>(n, &parse_poly(s))).collect();
    println!("# problem {} n={} k={} targets={} roots={}", name, n, k, targets.len(), roots.len());
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let res: Mutex<(u64, usize, bool, bool)> = Mutex::new((0, 0, false, false));
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut ctx = Ctx::<W>::new(n, targets.clone(), k);
                ctx.limit = limit;
                ctx.greedy = std::env::args().any(|a| a == "--greedy");
                ctx.finder = std::env::args().any(|a| a == "--finder");
                loop {
                    let r = next.fetch_add(1, Ordering::SeqCst);
                    if r >= roots.len() || stop.load(Ordering::Relaxed) {
                        break;
                    }
                    let s0 = ctx.states;
                    let t1 = Instant::now();
                    let f = ctx.run(&roots[r..r + 1]);
                    let mut g = res.lock().unwrap();
                    g.0 += ctx.states - s0;
                    g.1 += 1;
                    if ctx.aborted {
                        g.3 = true;
                        ctx.aborted = false;
                    }
                    if let Some((gens, gates)) = f {
                        if !g.2 {
                            g.2 = true;
                            stop.store(true, Ordering::SeqCst);
                            let txt = circuit_text(name, n, &targets, specs, &gens, &gates);
                            println!("FOUND circuit with {} ANDs (root {})", gates.len(), r);
                            print!("{}", txt);
                            if let Some(o) = &out {
                                std::fs::write(o, &txt).unwrap();
                            }
                        }
                    }
                    if t1.elapsed().as_secs_f64() > 5.0 {
                        println!("root {} plane ({},{}) states {} time {:.1}s", r, roots[r].0, roots[r].1, ctx.states - s0, t1.elapsed().as_secs_f64());
                        std::io::stdout().flush().unwrap();
                    }
                }
            });
        }
    });
    let g = res.into_inner().unwrap();
    println!("# SUMMARY problem {} k={} roots done {}/{} found={} aborted={} states={}", name, k, g.1, roots.len(), g.2, g.3, g.0);
    if !g.2 && !g.3 && g.1 == roots.len() {
        println!("# RESULT: no circuit with <= {} AND gates", k);
    }
}
