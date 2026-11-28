//! mcwide: the exact search of src/main.rs for matrix formats with up to 12 inputs.
//! usage: mcwide <problem> <k> [--no-orbits] [--orbits-only] [--threads N] [--roots a:b]
//!               [--prefix "a,b;c,d"] [--member] [--out file]
//! Problems: mm222 mm123 mm221 (validation, same groups as src/main.rs), mm123x, mm223, mm124,
//! mm124x, mm133, mm133x.  See README_formats.md.

mod w1 {
    pub const W: usize = 1;
    include!("core.rs");
}
mod w4 {
    pub const W: usize = 4;
    include!("core.rs");
}
mod w16 {
    pub const W: usize = 16;
    include!("core.rs");
}
mod w64 {
    pub const W: usize = 64;
    include!("core.rs");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: mcwide <problem> <k> [options]");
        std::process::exit(2);
    }
    let n = w1::problem_n(&args[1]);
    match n {
        0..=6 => w1::run(w1::problem(&args[1]), &args),
        7..=8 => w4::run(w4::problem(&args[1]), &args),
        9..=10 => w16::run(w16::problem(&args[1]), &args),
        _ => w64::run(w64::problem(&args[1]), &args),
    }
}
