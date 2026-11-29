/-
  BB9/Arith3Adic.lean
  Pure integer 3-adic valuation countdown helpers (zero rationals, zero Mathlib, zero Classical).
  Shared by `BB9/Main.lean` and also packaged as a standalone theorem `countdown_3adic`.
-/

namespace BB9

theorem int_pow_add (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem int_pow_one (x : Int) : x ^ 1 = x := by
  rw [Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem int_ofNat_pow (a n : Nat) : ((a ^ n : Nat) : Int) = (a : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, ih]

theorem neg2_pow_mod3 (n : Nat) : (3 : Int) ∣ ((-2 : Int) ^ n - 1) := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨-2 * c - 1, ?_⟩
    rw [Int.pow_succ]
    omega

theorem pow3_succ_int (n : Nat) : (3 : Int) ^ (n + 1) = (3 : Int) ^ n * 3 :=
  Int.pow_succ 3 n

theorem pow3_dvd_of_le {a b : Nat} (h : a ≤ b) : (3 : Int) ^ a ∣ (3 : Int) ^ b := by
  refine ⟨(3 : Int) ^ (b - a), ?_⟩
  rw [← int_pow_add, Nat.add_sub_of_le h]

theorem mul3_cancel_int {x y : Int} (h : 3 * x = 3 * y) : x = y := by
  omega

theorem nat_3adic_to_int {B M : Nat} (h : 2 * B + 9 = 5 * 3 ^ (M + 1)) :
    2 * (B : Int) + 9 = 5 * (3 : Int) ^ (M + 1) := by
  have hc := congrArg (fun n : Nat => (n : Int)) h
  simpa [Int.ofNat_add, Int.ofNat_mul, int_ofNat_pow] using hc

/-- Single round-3 algebra step: from `3*q4 = 3*(3^(M1+2)*d3) - 2*(3^(M1+2)*d2 - 10*3^M1 + 4) + 8`,
    deduce `3^(M1+1) ∣ (q4 - 20 * 3^(M1 - 1))`. -/
theorem round3_to_round4_3adic {M1 : Nat} (hM1 : 2 ≤ M1) {q4 d2 d3 : Int}
    (hstep : 3 * q4 = 3 * ((3 : Int) ^ (M1 + 2) * d3) -
      2 * ((3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4) + 8) :
    (3 : Int) ^ (M1 + 1) ∣ (q4 - 20 * (3 : Int) ^ (M1 - 1)) := by
  have hpowM1 : (3 : Int) ^ M1 = (3 : Int) ^ (M1 - 1) * 3 := by
    have : M1 = (M1 - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact pow3_succ_int (M1 - 1)
  have hpowM12 : (3 : Int) ^ (M1 + 2) = (3 : Int) ^ (M1 + 1) * 3 := pow3_succ_int (M1 + 1)
  rw [hpowM1, hpowM12] at hstep
  refine ⟨3 * d3 - 2 * d2, ?_⟩
  let P := (3 : Int) ^ (M1 + 1)
  apply mul3_cancel_int
  have h3 : 3 * (P * (3 * d3 - 2 * d2)) =
      3 * (P * 3 * d3) - 2 * (P * 3 * d2) := by
    have a1 : P * (3 * d3 - 2 * d2) = P * (3 * d3) - P * (2 * d2) := Int.mul_sub P _ _
    have a2 : 3 * (P * (3 * d3) - P * (2 * d2)) = 3 * (P * (3 * d3)) - 3 * (P * (2 * d2)) := Int.mul_sub 3 _ _
    have a3 : P * 3 * d3 = P * (3 * d3) := Int.mul_assoc P 3 d3
    have a4 : 3 * (P * (2 * d2)) = 2 * (P * 3 * d2) := by
      calc 3 * (P * (2 * d2))
          = 3 * (2 * (P * d2)) := by rw [← Int.mul_assoc P 2 d2, Int.mul_comm P 2, Int.mul_assoc 2 P d2]
        _ = 2 * (3 * (P * d2)) := by rw [← Int.mul_assoc 3 2, Int.mul_comm 3 2, Int.mul_assoc 2 3]
        _ = 2 * (P * 3 * d2)   := by rw [← Int.mul_assoc 3 P d2, Int.mul_comm 3 P]
    rw [a1, a2, a3, a4]
  dsimp [P] at h3 ⊢
  omega

/-- Single `j → j + 1` repelling fixed-point step in `Int`:
    if `3^(M1 + 1 - j) ∣ (qj - (-2)^j * 20 * 3^(M1 - 1 - j))`, `3^(M1+2) ∣ B_term`, and
    `3 * qnext = 3 * B_term - 2 * qj`, then
    `3^(M1 + 1 - (j + 1)) ∣ (qnext - (-2)^(j + 1) * 20 * 3^(M1 - 1 - (j + 1)))`. -/
theorem step_j_3adic {M1 j : Nat} (hj : j + 1 ≤ M1 - 1) {qj qnext B_term : Int}
    (hinv : (3 : Int) ^ (M1 + 1 - j) ∣ (qj - (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j)))
    (hB : (3 : Int) ^ (M1 + 2) ∣ B_term)
    (hst : 3 * qnext = 3 * B_term - 2 * qj) :
    (3 : Int) ^ (M1 + 1 - (j + 1)) ∣
      (qnext - (-2 : Int) ^ (j + 1) * 20 * (3 : Int) ^ (M1 - 1 - (j + 1))) := by
  obtain ⟨d, hd⟩ := hB
  obtain ⟨c, hc⟩ := hinv
  have h3a : (3 : Int) ^ (M1 + 1 - j) = (3 : Int) ^ (M1 + 1 - (j + 1)) * 3 := by
    have : M1 + 1 - j = (M1 + 1 - (j + 1)) + 1 := by omega
    conv => lhs; rw [this]
    exact pow3_succ_int _
  have h3b : (3 : Int) ^ (M1 - 1 - j) = (3 : Int) ^ (M1 - 1 - (j + 1)) * 3 := by
    have : M1 - 1 - j = (M1 - 1 - (j + 1)) + 1 := by omega
    conv => lhs; rw [this]
    exact pow3_succ_int _
  obtain ⟨e, he⟩ := pow3_dvd_of_le (a := M1 + 1 - (j + 1)) (b := M1 + 2) (by omega)
  have hqj : qj = (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j) +
      (3 : Int) ^ (M1 + 1 - j) * c := by omega
  rw [hd, hqj, h3a, h3b, he] at hst
  refine ⟨e * d - 2 * c, ?_⟩
  let P := (3 : Int) ^ (M1 + 1 - (j + 1))
  let Qp := (3 : Int) ^ (M1 - 1 - (j + 1))
  let T := (-2 : Int) ^ j
  have hpow2 : (-2 : Int) ^ (j + 1) = T * (-2) := Int.pow_succ (-2) j
  rw [hpow2]
  apply mul3_cancel_int
  have a1 : 3 * (P * (e * d - 2 * c)) = 3 * (P * e * d) - 2 * (P * 3 * c) := by
    have b1 : P * (e * d - 2 * c) = P * (e * d) - P * (2 * c) := Int.mul_sub P _ _
    have b2 : 3 * (P * (e * d) - P * (2 * c)) = 3 * (P * (e * d)) - 3 * (P * (2 * c)) := Int.mul_sub 3 _ _
    have b3 : P * e * d = P * (e * d) := Int.mul_assoc P e d
    have b4 : 3 * (P * (2 * c)) = 2 * (P * 3 * c) := by
      calc 3 * (P * (2 * c))
          = 3 * (2 * (P * c)) := by rw [← Int.mul_assoc P 2 c, Int.mul_comm P 2, Int.mul_assoc 2 P c]
        _ = 2 * (3 * (P * c)) := by rw [← Int.mul_assoc 3 2, Int.mul_comm 3 2, Int.mul_assoc 2 3]
        _ = 2 * (P * 3 * c)   := by rw [← Int.mul_assoc 3 P c, Int.mul_comm 3 P]
    rw [b1, b2, b3, b4]
  have a2 : 3 * (T * (-2) * 20 * Qp) = -2 * (T * 20 * (Qp * 3)) := by
    calc 3 * (T * (-2) * 20 * Qp)
        = (-2) * (3 * (T * 20 * Qp)) := by
            have : T * (-2) * 20 * Qp = (-2) * (T * 20 * Qp) := by
              rw [Int.mul_comm T (-2), Int.mul_assoc (-2) T 20, Int.mul_assoc (-2) (T * 20) Qp]
            rw [this, ← Int.mul_assoc 3 (-2), Int.mul_comm 3 (-2), Int.mul_assoc (-2) 3]
      _ = -2 * (T * 20 * (Qp * 3)) := by
            rw [Int.mul_comm Qp 3, ← Int.mul_assoc (T * 20) 3 Qp, Int.mul_comm (T * 20) 3, Int.mul_assoc 3 (T * 20) Qp]
  dsimp [P, Qp, T] at a1 a2 ⊢
  omega

/-- Standalone 3-adic countdown theorem over abstract sequences `k B : Nat → Nat`. -/
theorem countdown_3adic
    (M1 : Nat) (hM1 : 2 ≤ M1)
    (k B : Nat → Nat)
    (hk1 : k 1 = 4)
    (hB1 : (2 * (B 1 : Int) + 9) = 5 * (3 : Int) ^ (M1 + 1))
    (hBr : ∀ r, 2 ≤ r → r ≤ M1 + 2 → (3 : Int) ^ (M1 + 2) ∣ (2 * (B r : Int) + 9))
    (hstep1 : ∀ r, 1 ≤ r → r ≤ M1 + 2 → k r % 3 = 1 →
      3 * k (r + 1) + 2 * k r = 3 * B r + 5)
    (hstep2 : ∀ r, 1 ≤ r → r ≤ M1 + 2 → k r % 3 = 2 →
      3 * k (r + 1) + 2 * k r = 3 * B r + 1) :
    (∀ r, 1 ≤ r → r ≤ M1 + 2 → k r % 3 ≠ 0) ∧ k (M1 + 3) % 3 = 0 := by
  let q : Nat → Int := fun r => 2 * (k r : Int) + 5
  have hq_mod : ∀ r,
      (q r % 3 = 0 → k r % 3 = 2) ∧
      (q r % 3 = 1 → k r % 3 = 1) ∧
      (q r % 3 = 2 → k r % 3 = 0) := fun r => by dsimp [q]; omega
  have hq_step1 : ∀ r, 1 ≤ r → r ≤ M1 + 2 → k r % 3 = 1 →
      3 * q (r + 1) = 3 * (2 * (B r : Int) + 9) - 2 * q r + 8 := by
    intro r hr1 hr2 hmod; have hs := hstep1 r hr1 hr2 hmod; dsimp [q]; omega
  have hq_step2 : ∀ r, 1 ≤ r → r ≤ M1 + 2 → k r % 3 = 2 →
      3 * q (r + 1) = 3 * (2 * (B r : Int) + 9) - 2 * q r := by
    intro r hr1 hr2 hmod; have hs := hstep2 r hr1 hr2 hmod; dsimp [q]; omega

  -- Round 1
  have hk1_mod : k 1 % 3 = 1 := by omega
  have hq2 : q 2 = 5 * (3 : Int) ^ (M1 + 1) - 6 := by
    have h := hq_step1 1 (by omega) (by omega) hk1_mod
    have hq1 : q 1 = 13 := by dsimp [q]; omega
    change 3 * q 2 = _ at h
    rw [hB1, hq1] at h
    omega
  have hk2_mod : k 2 % 3 = 2 := by
    apply (hq_mod 2).1; rw [hq2, pow3_succ_int]; omega

  -- Round 2
  obtain ⟨d2, hd2⟩ := hBr 2 (by omega) (by omega)
  have hq3 : q 3 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4 := by
    have h := hq_step2 2 (by omega) (by omega) hk2_mod
    change 3 * q 3 = _ at h
    rw [hd2, hq2, pow3_succ_int M1] at h
    omega
  have hk3_mod : k 3 % 3 = 1 := by
    apply (hq_mod 3).2.1
    rw [hq3]
    obtain ⟨u1, hu1⟩ := pow3_dvd_of_le (a := 1) (b := M1) (by omega)
    obtain ⟨u2, hu2⟩ := pow3_dvd_of_le (a := 1) (b := M1 + 2) (by omega)
    rw [int_pow_one] at hu1 hu2
    rw [hu1, hu2, Int.mul_assoc 3 u2 d2]
    omega

  -- Round 3
  obtain ⟨d3, hd3⟩ := hBr 3 (by omega) (by omega)
  have hq4_inv : (3 : Int) ^ (M1 + 1) ∣ (q 4 - 20 * (3 : Int) ^ (M1 - 1)) := by
    have h := hq_step1 3 (by omega) (by omega) hk3_mod
    change 3 * q 4 = _ at h
    rw [hd3, hq3] at h
    exact round3_to_round4_3adic hM1 h

  -- Rounds 4 .. M1 + 3
  have hloop : ∀ j, j ≤ M1 - 1 →
      (3 : Int) ^ (M1 + 1 - j) ∣ (q (4 + j) - (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j)) ∧
      (∀ i, i < j → k (4 + i) % 3 = 2) := by
    intro j hj
    induction j with
    | zero => exact ⟨by simpa using hq4_inv, fun i hi => by omega⟩
    | succ j ih =>
      obtain ⟨hinv_j, hprev⟩ := ih (by omega)
      have hkj_mod : k (4 + j) % 3 = 2 := by
        apply (hq_mod (4 + j)).1
        obtain ⟨c, hc⟩ := hinv_j
        obtain ⟨u1, hu1⟩ := pow3_dvd_of_le (a := 1) (b := M1 + 1 - j) (by omega)
        obtain ⟨u2, hu2⟩ := pow3_dvd_of_le (a := 1) (b := M1 - 1 - j) (by omega)
        rw [int_pow_one] at hu1 hu2
        rw [hu1, hu2] at hc
        have hmul1 : (-2 : Int) ^ j * 20 * (3 * u2) = 3 * ((-2 : Int) ^ j * 20 * u2) := by
          rw [← Int.mul_assoc, Int.mul_comm ((-2 : Int) ^ j * 20) 3, Int.mul_assoc]
        have hmul2 : 3 * u1 * c = 3 * (u1 * c) := Int.mul_assoc 3 u1 c
        rw [hmul1, hmul2] at hc
        omega
      have hst := hq_step2 (4 + j) (by omega) (by omega) hkj_mod
      rw [show (4 + j) + 1 = 4 + (j + 1) by omega] at hst
      have hinv_next := step_j_3adic hj hinv_j (hBr (4 + j) (by omega) (by omega)) hst
      refine ⟨hinv_next, ?_⟩
      intro i hi
      by_cases hij : i = j
      · subst hij; exact hkj_mod
      · exact hprev i (by omega)

  obtain ⟨hinv_last, hall_loop⟩ := hloop (M1 - 1) (Nat.le_refl _)
  constructor
  · intro r hr1 hr2
    by_cases h1 : r = 1
    · subst h1; omega
    · by_cases h2 : r = 2
      · subst h2; omega
      · by_cases h3 : r = 3
        · subst h3; omega
        · have hi := hall_loop (r - 4) (by omega)
          rw [show 4 + (r - 4) = r by omega] at hi
          omega
  · rw [show 4 + (M1 - 1) = M1 + 3 by omega,
        show M1 - 1 - (M1 - 1) = 0 by omega,
        show M1 + 1 - (M1 - 1) = 2 by omega] at hinv_last
    simp only [Int.pow_zero, Int.mul_one] at hinv_last
    obtain ⟨c, hc⟩ := hinv_last
    obtain ⟨m, hm⟩ := neg2_pow_mod3 (M1 - 1)
    apply (hq_mod (M1 + 3)).2.2
    have hpow2 : (3 : Int) ^ 2 = 9 := by decide
    rw [hpow2] at hc
    have hneg : (-2 : Int) ^ (M1 - 1) = 3 * m + 1 := by omega
    rw [hneg] at hc
    omega

end BB9
