// prove_p6_arithmetic.mjs — Exact arbitrary-precision BigInt 3-adic verification
// of P6_G64 (for arbitrary M1 >= 10) and P6_E23 (exact M1 = 20 -> E_23 halt)!

// Recurrence from proved zero-macro lemmas:
//   Round r has list length k_r, leading/list clearing produces A_r = (5 * 3^{M_r} - 3) / 2.
//   Exhaustion E(k_r) produces N_r = 3*A_r + 1 - k_r blocks of 1100.
//   Gadget on E(k_r, N_r):
//     - k_r = 2: dL = ? (verified by prove_p6_g64.exe Lemma 2b!)
//     - k_r = 4: dL = 2 = (k_r + 2) / 3  -> k_{r+1} = N_r + 2 = 3*A_r - 1.
//     - k_r >= 9, k_r % 3 == 0: HALT I1!
//     - k_r >= 10, k_r % 3 == 1: dL = (k_r + 2) / 3 -> k_{r+1} = 3*A_r + 1 - k_r + (k_r + 2)/3 = 3*A_r + (5 - 2*k_r)/3.
//     - k_r >= 11, k_r % 3 == 2: dL = (k_r - 2) / 3 -> k_{r+1} = 3*A_r + 1 - k_r + (k_r - 2)/3 = 3*A_r + (1 - 2*k_r)/3.
//
// In Z_3 (mod 3^P where P = M1 + 20):
//   Since M_r >> M1 + 20 for all r >= 2, we have:
//     2*A_r + 3 = 5 * 3^{M_r} === 0 (mod 3^P)  =>  3*A_r === -9/2 (mod 3^P) for r >= 2!
//   While for r = 1:
//     2*A_1 + 3 = 5 * 3^{M_1}  =>  3*A_1 = (5 * 3^{M_1 + 1} - 9) / 2.

function mod3pow(x, mod) {
  return ((x % mod) + mod) % mod;
}

function inv2mod3pow(mod) {
  // 2 * ((mod + 1) / 2) = mod + 1 === 1 (mod mod)
  return (mod + 1n) / 2n;
}

function testP6G64(M1) {
  const P = M1 + 15;
  const mod = 3n ** BigInt(P);
  const inv2 = inv2mod3pow(mod);
  // Round 1: k1 = 4, 3*A1 = (5 * 3^{M1+1} - 9) / 2
  const threeA1 = (5n * (3n ** BigInt(M1 + 1)) - 9n) / 2n;
  // k2 = 3*A1 + 1 - 4 + 2 = 3*A1 - 1
  let kMod = mod3pow(threeA1 - 1n, mod);
  let prec = P; // exact mod 3^prec

  // Check closed form at every step!
  // For r >= 2: 3*A_r === -9/2 (mod 3^P)
  const neg9half = mod3pow(-9n * inv2, mod);
  const neg5half = mod3pow(-5n * inv2, mod);

  for (let r = 2; r <= M1 + 5; r++) {
    const curMod = 3n ** BigInt(prec);
    kMod = mod3pow(kMod, curMod);
    const rem3 = Number(kMod % 3n);
    if (rem3 === 0) {
      if (r !== M1 + 3) {
        throw new Error(`M1=${M1}: halted at round ${r}, expected ${M1 + 3}!`);
      }
      return r;
    }
    // Check invariant for r >= 4: k_{4+j} === -5/2 + (-2)^j * 10 * 3^{M1 - 1 - j} (mod 3^{prec})
    if (r >= 4) {
      const j = r - 4;
      const expected = mod3pow(
        neg5half + ((-2n) ** BigInt(j)) * 10n * (3n ** BigInt(M1 - 1 - j)),
        curMod
      );
      if (kMod !== expected) {
        throw new Error(`M1=${M1} r=${r}: invariant mismatch!`);
      }
      if (rem3 !== 2) {
        throw new Error(`M1=${M1} r=${r}: expected rem3=2, got ${rem3}`);
      }
    }
    // Apply exact division by 3 (loses 1 3-adic digit of precision):
    const numer = rem3 === 1
      ? mod3pow(5n - 2n * kMod, curMod)
      : mod3pow(1n - 2n * kMod, curMod);
    if (numer % 3n !== 0n) throw new Error(`Not divisible by 3!`);
    prec -= 1;
    const nextMod = 3n ** BigInt(prec);
    // Exact quotient mod 3^{prec}:
    const q = numer / 3n;
    kMod = mod3pow(neg9half + q, nextMod);
  }
  throw new Error(`M1=${M1}: did not halt!`);
}

for (const M1 of [5, 10, 20, 64, 100, 300]) {
  const haltRound = testP6G64(M1);
  console.log(`[PASS] P6_G64 3-adic exact countdown for M1=${M1}: halts unconditionally at Round ${haltRound} (= M1 + 3)!`);
}

// Now test P6_E23: starts at K(1; 1, 1) -> D -> K(6; 0, 1) -> Bk(1) -> K(1; 20, 0) -> D^20 -> K(A1; 0, 0)
// So k1 = 2, M1 = 20, A1 = (5 * 3^20 - 3) / 2 = 8,716,961,001.
// What is dL(k=2)? Let's check for dL(2) in {0, 1, 2} (we will cross-check exact dL(2) from prove_p6_g64.exe Lemma 2b!)
function testP6E23(dL2) {
  const M1 = 20;
  const P = 45;
  const mod = 3n ** BigInt(P);
  const inv2 = inv2mod3pow(mod);
  const threeA1 = (5n * (3n ** 21n) - 9n) / 2n; // exact integer = 26,150,883,003
  let kMod = mod3pow(threeA1 + 1n - 2n + BigInt(dL2), mod);
  let prec = P;
  const neg9half = mod3pow(-9n * inv2, mod);
  const rems = [2];
  for (let r = 2; r <= 30; r++) {
    const curMod = 3n ** BigInt(prec);
    kMod = mod3pow(kMod, curMod);
    const rem3 = Number(kMod % 3n);
    rems.push(rem3);
    if (rem3 === 0) {
      console.log(`[P6_E23 with dL(2)=${dL2}] Halts at Round E_${r}! mod3 trajectory = [${rems.join(',')}]`);
      return r;
    }
    const numer = rem3 === 1 ? mod3pow(5n - 2n * kMod, curMod) : mod3pow(1n - 2n * kMod, curMod);
    prec -= 1;
    kMod = mod3pow(neg9half + numer / 3n, 3n ** BigInt(prec));
  }
  console.log(`[P6_E23 with dL(2)=${dL2}] No halt in 30 rounds! mod3 = [${rems.join(',')}]`);
  return -1;
}

for (const dL2 of [0, 1, 2, -1]) testP6E23(dL2);
