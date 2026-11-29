// redteam_p6_g64.rs — COMPLETELY INDEPENDENT, ZERO-TRUST CELL-BY-CELL RED-TEAM AUDITOR
// Built strictly from the raw TM strings posted in #46, WITHOUT reading w4_h003/ code!

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Tr { w: u8, d: i8, nx: i8 }
const UNDEF: Tr = Tr { w: 0, d: 0, nx: -1 };

struct Tm { t: Vec<[Tr; 2]> }
fn parse_tm(s: &str) -> Tm {
    Tm {
        t: s.trim().split('_').map(|p| {
            let b = p.as_bytes();
            let mut r = [UNDEF; 2];
            for c in 0..2 {
                let x = &b[c*3..c*3+3];
                if x == b"---" || x[2] == b'Z' { r[c] = UNDEF; }
                else { r[c] = Tr { w: x[0]-b'0', d: if x[1]==b'L'{-1}else{1}, nx: (x[2]-b'A') as i8 }; }
            }
            r
        }).collect()
    }
}

fn render(tape: &[u8], off: i32, head: i32, lo: i32, hi: i32) -> String {
    let mut s = String::new();
    for p in (lo - 2)..=(hi + 2) {
        let v = tape[(p + off) as usize];
        if p == head { s.push('['); s.push((b'0'+v) as char); s.push(']'); }
        else { s.push((b'0'+v) as char); }
    }
    s
}

// Step 1: Pure blank-tape trace to discover EXACT K-configuration syntax and startup steps!
fn trace_blank(name: &str, tm_s: &str, watch_steps: &[u64]) {
    println!("\n=== 1. BLANK-TAPE PURE CELL-BY-CELL STARTUP: {} ===", name);
    let tm = parse_tm(tm_s);
    const SZ: usize = 200_000;
    const OFF: i32 = 100_000;
    let mut tape = vec![0u8; SZ];
    let mut h = 0i32; let mut q = 0i8; // start = A!
    let mut lo = 0i32; let mut hi = 0i32;
    let mut hi_events = 0;
    for step in 0..=3000u64 {
        let sym = tape[(h+OFF) as usize] as usize;
        if watch_steps.contains(&step) {
            println!("  [WATCH step={:4}] st={}({}) h={:4} [lo={:4},hi={:4}] tape={}",
                step, (b'A'+q as u8) as char, sym, h, lo, hi, render(&tape, OFF, h, lo, hi));
        }
        // Also watch whenever C reads 1 (exhaustion intercept 0LH / 1LH) or H/I is visited!
        if (q == 2 && sym == 1) || q >= 7 {
            hi_events += 1;
            if hi_events <= 25 {
                println!("  [HI/C1 step={:4}] st={}({}) h={:4} [lo={:4},hi={:4}] tape={}",
                    step, (b'A'+q as u8) as char, sym, h, lo, hi,
                    if hi - lo <= 140 { render(&tape, OFF, h, lo, hi) } else { format!("span={}", hi-lo+1) });
            }
        }
        let tr = tm.t[q as usize][sym];
        if tr.nx < 0 { println!("  HALT_{}{}@{}", (b'A'+q as u8) as char, sym, step); break; }
        tape[(h+OFF) as usize] = tr.w; h += tr.d as i32; q = tr.nx;
        if h < lo { lo = h; }
        if h > hi { hi = h; }
    }
}

// Parse standard champ_231 K-tape (we will verify exact syntax from step 535/1161/208 first,
// and also run a raw K-moment finder on P6_G64!).
fn find_k_moments(name: &str, tm_s: &str, max_steps: u64) {
    println!("\n=== 2. FINDING K-MOMENTS & CORE RULES ON {} ===", name);
    let tm = parse_tm(tm_s);
    const SZ: usize = 200_000;
    const OFF: i32 = 100_000;
    let mut tape = vec![0u8; SZ];
    let mut h = 0i32; let mut q = 0i8;
    let mut lo = 0i32; let mut hi = 0i32;
    let mut printed = 0;
    for step in 0..=max_steps {
        let sym = tape[(h+OFF) as usize] as usize;
        // Print when head is at rightmost edge (h >= hi) or leftmost edge (h <= lo) after step 200
        if step >= 180 && ((h <= lo && q == 1 && sym == 0) || (h <= lo && q == 0 && sym == 0) || (h >= hi && q == 0 && sym == 0) || (h >= hi && q == 2 && sym == 0)) {
            if printed < 35 && hi - lo <= 160 {
                printed += 1;
                println!("  @{:6} {}({}) h={:4} [lo={:4},hi={:4}] {}",
                    step, (b'A'+q as u8) as char, sym, h, lo, hi, render(&tape, OFF, h, lo, hi));
            }
        }
        let tr = tm.t[q as usize][sym];
        if tr.nx < 0 { println!("  HALT@{}", step); break; }
        tape[(h+OFF) as usize] = tr.w; h += tr.d as i32; q = tr.nx;
        if h < lo { lo = h; }
        if h > hi { hi = h; }
    }
}

fn main() {
    let p6 = "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---";
    let p6_232 = "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_1LC0RA_1LG0LI_1LH---";
    let p6_e23 = "1RF1LA_1RC1RB_0RD0LH_0LE0LD_0LA1LE_1RB0RG_0LD0RB_1LG0LI_1LH---";
    let p7_e9 = "1RF1LA_1RC1RB_0RD1LH_0LE0LD_0LA1LE_1RB0RG_0LD0RB_---0LI_1LG---";

    trace_blank("P6_G64", p6, &[535, 1161]);
    trace_blank("P6_G64_232", p6_232, &[557]);
    trace_blank("P6_E23", p6_e23, &[208]);
    trace_blank("P7_E9", p7_e9, &[208]);

    find_k_moments("P6_G64", p6, 5000);
    find_k_moments("P6_E23", p6_e23, 2000);
}
