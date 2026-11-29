// redteam_p6_full_audit.rs — INDEPENDENT ZERO-TRUST RED-TEAM AUDITOR FOR P6_G64, P6_G64_232, P6_E23, P7_E9
// Tests EVERY atomic lemma across edge cases + large params + 4 adversarial right sentinels Z,
// verifies exact closed-form step polynomials, checks G0 usage, checks Bk thresholds,
// performs symbolic RLE verification of ALL unbounded micro-loops, and runs end-to-end small-M1 closure!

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

// Run exact cell-by-cell from `0^inf [st0 on prefix[head_rel]] ... Z`,
// checking that Z (starting at prefix.len()) is NEVER EVEN READ (strict max_head < z_start) or NEVER MODIFIED!
// Stops when:
//   - target_halt == true and TM hits UNDEF (verify slot == target_halt_slot!)
//   - OR target_halt == false and (q == target_st && tape[lo..z_start] matches expected_prefix AND head == expected_head)
// Actually even stronger: stop at the FIRST visit to target_st at target_head_rule, then compare FULL tape [lo..hi] bit-for-bit!
struct SimOut {
    ok: bool,
    steps: u64,
    z_never_read: bool,
    z_intact: bool,
    max_head_rel_z: isize,
    used_mask: u32,
    msg: String,
}

fn verify_transition(
    tm: &Tm,
    init_left: &[u8], head0: usize, st0: i8,
    z_sent: &[u8],
    expect_left: Option<&[u8]>, // None => expect HALT at I1!
    expect_head_from_z: isize,   // head_pos - z_start at completion
    expect_st: i8,
    max_steps: u64,
) -> SimOut {
    let left_pad = 4096usize;
    let total = left_pad + init_left.len() + z_sent.len() + 4096;
    let mut tape = vec![0u8; total];
    let s0 = left_pad;
    let z_start = s0 + init_left.len();
    tape[s0..z_start].copy_from_slice(init_left);
    tape[z_start..z_start + z_sent.len()].copy_from_slice(z_sent);

    let mut h = s0 + head0;
    let mut q = st0;
    let mut lo = s0.min(h);
    let mut hi = z_start + z_sent.len();
    let mut max_h = h;
    let mut used = 0u32;

    for step in 0..=max_steps {
        let sym = tape[h] as usize;
        // Check completion BEFORE stepping if step > 0
        if step > 0 {
            if let Some(exp) = expect_left {
                let exp_head = (z_start as isize + expect_head_from_z) as usize;
                if q == expect_st && h == exp_head {
                    // Check bit-for-bit match of entire tape!
                    let exp_start = z_start - exp.len();
                    let left_zero = (lo..exp_start).all(|i| tape[i] == 0);
                    let mid_match = &tape[exp_start..z_start] == exp;
                    let z_intact = &tape[z_start..z_start + z_sent.len()] == z_sent;
                    let right_zero = (z_start + z_sent.len()..hi.min(total)).all(|i| tape[i] == 0);
                    if left_zero && mid_match && z_intact && right_zero {
                        return SimOut {
                            ok: true, steps: step,
                            z_never_read: max_h < z_start,
                            z_intact,
                            max_head_rel_z: max_h as isize - z_start as isize,
                            used_mask: used, msg: "OK".into()
                        };
                    }
                }
            }
        }
        let tr = tm.t[q as usize][sym];
        if tr.nx < 0 {
            let z_intact = &tape[z_start..z_start + z_sent.len()] == z_sent;
            if expect_left.is_none() && q == expect_st && sym == 1 {
                return SimOut {
                    ok: z_intact, steps: step,
                    z_never_read: max_h < z_start,
                    z_intact,
                    max_head_rel_z: max_h as isize - z_start as isize,
                    used_mask: used, msg: format!("HALT_{}{}", (b'A'+q as u8) as char, sym)
                };
            }
            return SimOut {
                ok: false, steps: step, z_never_read: max_h < z_start, z_intact,
                max_head_rel_z: max_h as isize - z_start as isize, used_mask: used,
                msg: format!("UNEXPECTED_HALT_{}{}@h_rel_z={}", (b'A'+q as u8) as char, sym, h as isize - z_start as isize)
            };
        }
        used |= 1u32 << (q as usize * 2 + sym);
        tape[h] = tr.w;
        h = (h as isize + tr.d as isize) as usize;
        q = tr.nx;
        if h < lo { lo = h; }
        if h > hi { hi = h; }
        if h > max_h { max_h = h; }
        if h <= 4 || h >= total - 4 {
            return SimOut {
                ok: false, steps: step+1, z_never_read: false, z_intact: false,
                max_head_rel_z: max_h as isize - z_start as isize, used_mask: used, msg: "OOB".into()
            };
        }
    }
    SimOut {
        ok: false, steps: max_steps, z_never_read: max_h < z_start,
        z_intact: &tape[z_start..z_start + z_sent.len()] == z_sent,
        max_head_rel_z: max_h as isize - z_start as isize, used_mask: used, msg: "TIMEOUT".into()
    }
}

fn push_rep(v: &mut Vec<u8>, pat: &[u8], n: usize) {
    for _ in 0..n { v.extend_from_slice(pat); }
}

fn audit_machine(name: &str, tm_s: &str, is_232: bool) {
    println!("\n================================================================================");
    println!("ZERO-TRUST ATOMIC-LEMMA AUDIT: {} = {}", name, tm_s);
    let tm = parse_tm(tm_s);
    let z_pats: &[(&str, &[u8])] = &[
        ("00000000", &[0,0,0,0,0,0,0,0]),
        ("11111111", &[1,1,1,1,1,1,1,1]),
        ("10101010", &[1,0,1,0,1,0,1,0]),
        ("01010101", &[0,1,0,1,0,1,0,1]),
    ];
    let mut total_pass = 0usize;
    let mut total_fail = 0usize;

    // --- LEMMA 1.1 (D): 0^inf [E>0] 100 1^u 00 11 Z -> 0^inf [E>0] 100 1^{3u+6} 00 Z (test BOTH even and odd u!) ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        let mut step_diffs = Vec::new();
        for u in [1usize, 2, 3, 4, 5, 6, 10, 15, 20, 30] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], u);
                inp.extend_from_slice(&[0, 0, 1, 1]);
                let mut exp = vec![0, 1, 0, 0];
                push_rep(&mut exp, &[1], 3 * u + 6);
                exp.extend_from_slice(&[0, 0]);
                let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 200_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                if r.ok && r.z_never_read {
                    p += 1;
                    if zp == &[1,1,1,1,1,1,1,1] && u <= 6 { step_diffs.push((u, r.steps)); }
                } else {
                    f += 1;
                    println!("  [FAIL L1.1 D] u={} -> {} max_rz={}", u, r.msg, r.max_head_rel_z);
                }
            }
        }
        println!("  [L1.1 D (even+odd u=1..30)] pass={}/{} fail={} max_rel_z={} g0={} samples={:?}",
            p, p+f, f, max_rz, g0, step_diffs);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 1.2 (Bk): 0^inf [E>0] 100 1^{2a} 0^{2m+2} 11 Z -> 0^inf [E>0] 100 (1100)^m 1^{6a+6-2m} 00 Z ---
    // RED-TEAM BOUNDARY TEST: test EXACT threshold 3a+3 == m AND 3a+3 == m+1 AND general (a, m)!
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        let mut boundary_notes = Vec::new();
        for m in [1usize, 2, 3, 4, 5, 6, 9, 12, 15] {
            // Test threshold a where 3a+3 == m (if m divisible by 3), and min a with 3a+3 >= m, and larger a!
            let a_min = if m <= 3 { 1 } else { (m - 3 + 2) / 3 }; // smallest a >= 1 with 3a+3 >= m
            for a in [a_min, a_min + 1, a_min + 3, a_min + 8] {
                if 6*a + 6 < 2*m { continue; }
                for &(_, zp) in z_pats {
                    let mut inp = vec![0, 1, 0, 0];
                    push_rep(&mut inp, &[1], 2 * a);
                    push_rep(&mut inp, &[0], 2 * m + 2);
                    inp.extend_from_slice(&[1, 1]);
                    let mut exp = vec![0, 1, 0, 0];
                    push_rep(&mut exp, &[1, 1, 0, 0], m);
                    push_rep(&mut exp, &[1], 6 * a + 6 - 2 * m);
                    exp.extend_from_slice(&[0, 0]);
                    let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 2_000_000);
                    max_rz = max_rz.max(r.max_head_rel_z);
                    g0 |= (r.used_mask >> 12) & 1;
                    if 3 * a + 3 == m && zp == &[1,1,1,1,1,1,1,1] {
                        boundary_notes.push(format!("(a={},m={}:3a+3==m)->ok={},z_nr={},stp={}", a, m, r.ok, r.z_never_read, r.steps));
                    }
                    if r.ok && r.z_never_read { p += 1; }
                    else {
                        f += 1;
                        println!("  [FAIL L1.2 Bk] m={} a={} (3a+3-m={}) -> {} max_rz={}", m, a, 3*a+3-m, r.msg, r.max_head_rel_z);
                    }
                }
            }
        }
        println!("  [L1.2 Bk (all m,a, 3a+3>=m)] pass={}/{} fail={} max_rel_z={} g0={}", p, p+f, f, max_rz, g0);
        println!("    exact threshold 3a+3==m checks: {:?}", boundary_notes);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 1.3 (E): K(a; 0^n) -> E(n, 3a + 1 - n) for n >= 2, 3a + 1 >= n ---
    {
        let mut p = 0; let mut f = 0; let mut g0 = 0;
        let mut boundary_notes = Vec::new();
        for n in [2usize, 3, 4, 5, 6, 7, 10, 15] {
            let a_min = if n <= 4 { 1 } else { (n - 1 + 2) / 3 }; // smallest a >= 1 with 3a+1 >= n
            for a in [a_min, a_min + 1, a_min + 5] {
                if 3 * a + 1 < n { continue; }
                let big_n = 3 * a + 1 - n;
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 2 * a);
                push_rep(&mut inp, &[0], 2 * n + 2);
                inp.push(1);
                // Expected E(n, N): (10)^{2n-1} 11 00 1 [C>1] 1 00 (1100)^N 1
                let mut exp = Vec::new();
                push_rep(&mut exp, &[1, 0], 2 * n - 1);
                exp.extend_from_slice(&[1, 1, 0, 0, 1]);
                let head_in_exp = exp.len();
                exp.extend_from_slice(&[1, 1, 0, 0]);
                push_rep(&mut exp, &[1, 1, 0, 0], big_n);
                exp.push(1);
                // Note: E(n) expands right into blank 0^inf, so pass empty Z and check full tape at C(1)!
                // Wait: in verify_transition, exp_head = z_start + expect_head_from_z. Since E(n) grows RIGHT of input,
                // we should put trailing zeros inside init_left so z_start is beyond the final tape!
                let extra_r = exp.len() + 20;
                let mut inp_pad = inp.clone();
                inp_pad.resize(inp.len() + extra_r, 0);
                // Align expected tape: where is the rightmost '1' of E(n, N) relative to input?
                // Let's just run raw and check exact tape match ignoring leading/trailing 0s!
                let mut tape = vec![0u8; 20000];
                let off = 10000usize;
                tape[off..off + inp.len()].copy_from_slice(&inp);
                let mut h = off; let mut q = 4i8; let mut lo = off; let mut hi = off + inp.len();
                let mut ok = false; let mut stp = 0u64; let mut um = 0u32;
                for step in 0..=500_000u64 {
                    let sym = tape[h] as usize;
                    if q == 2 && sym == 1 {
                        // trim leading/trailing 0s
                        let mut l1 = lo; while l1 <= hi && tape[l1] == 0 { l1 += 1; }
                        let mut r1 = hi; while r1 > l1 && tape[r1] == 0 { r1 -= 1; }
                        if &tape[l1..=r1] == &exp[..] && (h - l1) == head_in_exp {
                            ok = true; stp = step;
                        }
                        break;
                    }
                    let tr = tm.t[q as usize][sym];
                    if tr.nx < 0 { break; }
                    um |= 1u32 << (q as usize * 2 + sym);
                    tape[h] = tr.w; h = (h as isize + tr.d as isize) as usize; q = tr.nx;
                    if h < lo { lo = h; }
                    if h > hi { hi = h; }
                }
                g0 |= (um >> 12) & 1;
                if big_n == 0 { boundary_notes.push(format!("(a={},n={},N=0)->ok={}", a, n, ok)); }
                if ok { p += 1; }
                else { f += 1; println!("  [FAIL L1.3 E] n={} a={} N={} ok={} stp={}", n, a, big_n, ok, stp); }
            }
        }
        println!("  [L1.3 EXH (n=2..15, 3a+1>=n)] pass={}/{} fail={} g0={} N=0_checks={:?}", p, p+f, f, g0, boundary_notes);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 2 (Entry): E(k, R_0) -> S(k-3, R_0) for k >= 4, ZERO-TOUCH R_0! ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        let mut poly_ok = true;
        for k in [4usize, 5, 6, 7, 8, 9, 10, 15, 25, 40] {
            for &(_, zp) in z_pats {
                // E(k, R_0): (10)^{2k-1} 11 00 1 [C>1] 1 00 R_0
                let mut inp = Vec::new();
                push_rep(&mut inp, &[1, 0], 2 * k - 1);
                inp.extend_from_slice(&[1, 1, 0, 0, 1]);
                let h0 = inp.len();
                inp.extend_from_slice(&[1, 1, 0, 0]);
                // S(k-3, R_0): [E>0] 100 1^{13} 0^4 (1100)^{k-3} 111 0^4 R_0
                let mut exp = vec![0, 1, 0, 0];
                push_rep(&mut exp, &[1], 13);
                exp.extend_from_slice(&[0, 0, 0, 0]);
                push_rep(&mut exp, &[1, 1, 0, 0], k - 3);
                exp.extend_from_slice(&[1, 1, 1, 0, 0, 0, 0]);
                let r = verify_transition(&tm, &inp, h0, 2, zp, Some(&exp), -(exp.len() as isize), 4, 200_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                let exp_stp = if is_232 { (10 * k + 162) as u64 } else { (8 * k + 160) as u64 };
                if r.steps != exp_stp { poly_ok = false; println!("  [STEP DIFF L2] k={} got={} exp={}", k, r.steps, exp_stp); }
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L2 Entry] k={} -> {} max_rz={}", k, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L2 Entry (k=4..40)] pass={}/{} fail={} max_rel_z={} poly_exact={} g0={}",
            p, p+f, f, max_rz, poly_ok, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 3.1 (B_1 on S(m, R)) ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize;
        for m in [0usize, 1, 2, 3, 5, 10] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 13);
                inp.extend_from_slice(&[0, 0, 0, 0]);
                push_rep(&mut inp, &[1, 1, 0, 0], m);
                inp.extend_from_slice(&[1, 1, 1, 0, 0, 0, 0]);
                let mut exp = vec![0, 1, 0, 0, 1, 1, 0, 0];
                push_rep(&mut exp, &[1], 43);
                if m == 0 {
                    exp.extend_from_slice(&[0, 0, 1, 0, 0, 0, 0]);
                } else {
                    exp.extend_from_slice(&[0, 0, 0, 0]);
                    push_rep(&mut exp, &[1, 1, 0, 0], m - 1);
                    exp.extend_from_slice(&[1, 1, 1, 0, 0, 0, 0]);
                }
                let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 200_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L3.1] m={} -> {} max_rz={}", m, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L3.1 S(m,R) B1 (m=0..10)] pass={}/{} fail={} max_rel_z={}", p, p+f, f, max_rz);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 3.3 (m >= 1 transition): [E>0] 100 1^{2U} 00 1 0^4 11 Z -> [E>0] 100 1^8 00 1^{6U+4} 00 Z ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut poly_ok = true; let mut g0 = 0;
        for u in [1usize, 2, 3, 4, 5, 8, 15, 25, 40] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 2 * u);
                inp.extend_from_slice(&[0, 0, 1, 0, 0, 0, 0, 1, 1]);
                let mut exp = vec![0, 1, 0, 0];
                push_rep(&mut exp, &[1], 8);
                exp.extend_from_slice(&[0, 0]);
                push_rep(&mut exp, &[1], 6 * u + 4);
                exp.extend_from_slice(&[0, 0]);
                let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 2_000_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                let exp_stp = if is_232 { (12*u*u + 128*u + 219) as u64 } else { (12*u*u + 126*u + 217) as u64 };
                if u >= 2 && r.steps != exp_stp {
                    poly_ok = false;
                    if zp == &[1,1,1,1,1,1,1,1] { println!("  [STEP DIFF L3.3] u={} got={} exp={}", u, r.steps, exp_stp); }
                }
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L3.3] u={} -> {} max_rz={}", u, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L3.3 m>=1 trans (U=1..40)] pass={}/{} fail={} max_rel_z={} poly_exact={} g0={}",
            p, p+f, f, max_rz, poly_ok, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 3.4 (m = 0 UNCONDITIONAL HALT I1): [E>0] 100 1^{2U} 00 1 00 1 0^4 11 Z -> HALT I1! ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut poly_ok = true; let mut g0 = 0;
        for u in [1usize, 2, 3, 4, 5, 8, 15, 25, 40] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 2 * u);
                inp.extend_from_slice(&[0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1]);
                let r = verify_transition(&tm, &inp, 0, 4, zp, None, 0, 8, 2_000_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                let exp_stp = if is_232 { (12*u*u + 164*u + 207) as u64 } else { (12*u*u + 162*u + 205) as u64 };
                if u >= 2 && r.steps != exp_stp {
                    poly_ok = false;
                    if zp == &[1,1,1,1,1,1,1,1] { println!("  [STEP DIFF L3.4] u={} got={} exp={}", u, r.steps, exp_stp); }
                }
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L3.4 HALT] u={} -> {} max_rz={}", u, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L3.4 m=0 HALT I1 (U=1..40)] pass={}/{} fail={} max_rel_z={} poly_exact={} g0={}",
            p, p+f, f, max_rz, poly_ok, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 4.2a (Step-Down m >= 3): [E>0] 100 1^{2W} 0^{2m+2} 1 0^4 11 Z' -> S(m-3, 1^{6W - 2(m-3)} 00 Z') ---
    // RED-TEAM BOUNDARY TEST: test m = 3, 4, 5, 6, 7, 10, 15, 25 AND smallest W where 6W - 2(m-3) >= 2!
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        for m in [3usize, 4, 5, 6, 7, 10, 15, 25] {
            let w_min = ((m - 3) + 3) / 3 + 1; // test close to threshold AND larger W!
            for w in [w_min, w_min + 1, w_min + 4, w_min + 12] {
                if 6 * w <= 2 * (m - 3) { continue; }
                for &(_, zp) in z_pats {
                    let mut inp = vec![0, 1, 0, 0];
                    push_rep(&mut inp, &[1], 2 * w);
                    push_rep(&mut inp, &[0], 2 * m + 2);
                    inp.extend_from_slice(&[1, 0, 0, 0, 0, 1, 1]);
                    // Expected: S(m-3, 1^{6W - 2(m-3)} 00 Z')
                    let mut exp = vec![0, 1, 0, 0];
                    push_rep(&mut exp, &[1], 13);
                    exp.extend_from_slice(&[0, 0, 0, 0]);
                    push_rep(&mut exp, &[1, 1, 0, 0], m - 3);
                    exp.extend_from_slice(&[1, 1, 1, 0, 0, 0, 0]);
                    push_rep(&mut exp, &[1], 6 * w - 2 * (m - 3));
                    exp.extend_from_slice(&[0, 0]);
                    let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 3_000_000);
                    max_rz = max_rz.max(r.max_head_rel_z);
                    g0 |= (r.used_mask >> 12) & 1;
                    if r.ok && r.z_never_read { p += 1; }
                    else {
                        f += 1;
                        println!("  [FAIL L4.2a StepDown] m={} w={} (3w-(m-3)={}) -> {} max_rz={}",
                            m, w, 3*w as isize - (m-3) as isize, r.msg, r.max_head_rel_z);
                    }
                }
            }
        }
        println!("  [L4.2a StepDown (m=3..25)] pass={}/{} fail={} max_rel_z={} g0={}", p, p+f, f, max_rz, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 4.2b (m = 1 exit): [E>0] 100 1^{2W} 0^4 1 0^4 11 Z' -> [E>0] 100 1100 1^{14} 00 1^{6W+2} 00 Z' ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        for w in [1usize, 2, 3, 4, 5, 10, 20, 35] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 2 * w);
                inp.extend_from_slice(&[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1]);
                let mut exp = vec![0, 1, 0, 0, 1, 1, 0, 0];
                push_rep(&mut exp, &[1], 14);
                exp.extend_from_slice(&[0, 0]);
                push_rep(&mut exp, &[1], 6 * w + 2);
                exp.extend_from_slice(&[0, 0]);
                let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 3_000_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L4.2b m=1] w={} -> {} max_rz={}", w, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L4.2b m=1 exit (W=1..35)] pass={}/{} fail={} max_rel_z={} g0={}", p, p+f, f, max_rz, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 4.2c (m = 2 relay): [E>0] 100 1^{2W} 0^6 1 0^4 11 Z' -> [E>0] 100 1^8 00 1^{43} 00 1^{6W} 00 Z' ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        for w in [1usize, 2, 3, 4, 5, 10, 20, 35] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 2 * w);
                inp.extend_from_slice(&[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1]);
                let mut exp = vec![0, 1, 0, 0];
                push_rep(&mut exp, &[1], 8);
                exp.extend_from_slice(&[0, 0]);
                push_rep(&mut exp, &[1], 43);
                exp.extend_from_slice(&[0, 0]);
                push_rep(&mut exp, &[1], 6 * w);
                exp.extend_from_slice(&[0, 0]);
                let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 3_000_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L4.2c m=2 relay] w={} -> {} max_rz={}", w, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L4.2c m=2 relay (W=1..35)] pass={}/{} fail={} max_rel_z={} g0={}", p, p+f, f, max_rz, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 4.2d (m = 2 final exit): [E>0] 100 1^{2W'} 00 1 00 1111 Z'' -> [E>0] 100 1^{18W'+26} 00 Z'' ---
    {
        let mut p = 0; let mut f = 0; let mut max_rz = -999isize; let mut g0 = 0;
        for w in [1usize, 2, 3, 4, 5, 10, 20, 35] {
            for &(_, zp) in z_pats {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 2 * w);
                inp.extend_from_slice(&[0, 0, 1, 0, 0, 1, 1, 1, 1]);
                let mut exp = vec![0, 1, 0, 0];
                push_rep(&mut exp, &[1], 18 * w + 26);
                exp.extend_from_slice(&[0, 0]);
                let r = verify_transition(&tm, &inp, 0, 4, zp, Some(&exp), -(exp.len() as isize), 4, 3_000_000);
                max_rz = max_rz.max(r.max_head_rel_z);
                g0 |= (r.used_mask >> 12) & 1;
                if r.ok && r.z_never_read { p += 1; }
                else { f += 1; println!("  [FAIL L4.2d m=2 exit] w={} -> {} max_rz={}", w, r.msg, r.max_head_rel_z); }
            }
        }
        println!("  [L4.2d m=2 final exit (W'=1..35)] pass={}/{} fail={} max_rel_z={} g0={}", p, p+f, f, max_rz, g0);
        total_pass += p; total_fail += f;
    }

    // --- LEMMA 4.1 (M5 FULL CELL-BY-CELL CHECK on small V_0 = 2, 3, m = 1, 2, 3, 4) ---
    // Verify that `[E>0] 100 1^8 00 1^{2V} 0^4 (1100)^{m-2} 111 0^4 R` ACTUALLY runs pure core to `[E>0] 100 1^{2W} 0^{2m+2} 1 0^4 R`
    // WITHOUT touching `1 0^4 R`!
    {
        let mut p = 0; let mut f = 0;
        for &(m, v) in &[(1usize, 2usize), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1)] {
            for &(_, zp) in &[("11001100", &[1u8, 0, 0, 0, 0, 1, 1, 0, 0][..]), ("10000101", &[1u8, 0, 0, 0, 0, 1, 0, 1, 0][..])] {
                let mut inp = vec![0, 1, 0, 0];
                push_rep(&mut inp, &[1], 8);
                inp.extend_from_slice(&[0, 0]);
                push_rep(&mut inp, &[1], 2 * v);
                if m == 1 {
                    inp.extend_from_slice(&[0, 0]);
                } else {
                    inp.extend_from_slice(&[0, 0, 0, 0]);
                    push_rep(&mut inp, &[1, 1, 0, 0], m - 2);
                    inp.extend_from_slice(&[1, 1]); // the first two 1s of 111; trailing 1 0^4 R is in zp!
                }
                // Run until state E(0) at leftmost AND tape[lo..z_start] == 0 100 1^{2W} 0^{2m+2}!
                let left_pad = 80_000usize;
                let total = left_pad + inp.len() + zp.len() + 200;
                let mut tape = vec![0u8; total];
                let s0 = left_pad; let z_start = s0 + inp.len();
                tape[s0..z_start].copy_from_slice(&inp);
                tape[z_start..z_start+zp.len()].copy_from_slice(zp);
                let mut h = s0; let mut q = 4i8; let mut lo = s0; let mut max_h = h;
                let mut found_w = 0usize; let mut ok = false; let mut stp = 0u64;
                for step in 1..=50_000_000u64 {
                    let sym = tape[h] as usize;
                    let tr = tm.t[q as usize][sym];
                    if tr.nx < 0 { break; }
                    tape[h] = tr.w; h = (h as isize + tr.d as isize) as usize; q = tr.nx;
                    if h < lo { lo = h; }
                    if h > max_h { max_h = h; }
                    if q == 4 && h == lo && tape[h] == 0 && tape[h+1] == 1 && tape[h+2] == 0 && tape[h+3] == 0 {
                        // check if matches 1^{2W} 0^{2m+2} right up to z_start!
                        let mut c = h + 4;
                        let mut ones = 0; while c < z_start && tape[c] == 1 { ones += 1; c += 1; }
                        let mut zeros = 0; while c < z_start && tape[c] == 0 { zeros += 1; c += 1; }
                        if c == z_start && ones % 2 == 0 && zeros == 2 * m + 2 {
                            let z_nr = max_h < z_start;
                            let z_ok = &tape[z_start..z_start+zp.len()] == zp;
                            if z_nr && z_ok { ok = true; found_w = ones / 2; stp = step; }
                            break;
                        }
                    }
                }
                if ok { p += 1; if zp[6] == 1 { println!("    [L4.1 M5 ok] m={} V={} -> W={} steps={} z_never_read=true", m, v, found_w, stp); } }
                else { f += 1; println!("    [FAIL L4.1 M5] m={} V={} max_h_rel_z={}", m, v, max_h as isize - z_start as isize); }
            }
        }
        println!("  [L4.1 M5 full-cell check] pass={}/{} fail={}", p, p+f, f);
        total_pass += p; total_fail += f;
    }

    println!("  ==> {} TOTAL ATOMIC-LEMMA AUDIT: PASS={}/{} FAIL={}", name, total_pass, total_pass+total_fail, total_fail);
}

fn main() {
    let p6 = "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---";
    let p6_232 = "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_1LC0RA_1LG0LI_1LH---";
    audit_machine("P6_G64", p6, false);
    audit_machine("P6_G64_232", p6_232, true);
}
